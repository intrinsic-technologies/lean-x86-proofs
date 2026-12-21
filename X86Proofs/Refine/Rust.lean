import Lean

/-!
# `x86_refine`'s native library: loading it, and fingerprints

`libx86tac.so` is a native library (a shared object) with two things for `x86_refine`:
*fingerprints* of terms (each subterm's value on random inputs, hashed), by which the tactic pairs
the subterms of the two sides of an equation it must prove (`alignClose` in `Refine/Tactic.lean`),
and the *native tactics* (`X86Proofs/Native.lean`), which build proof terms themselves. This
module loads the library, writes Lean terms in the fingerprints' language and reads the answers.
Nothing the library says is trusted: a fingerprint only says which pairs are worth proving, and
every proof is a term the kernel checks.

**Where it is loaded from.** The library runs in Lean's own process. It is loaded on first use
(`Lean.loadDynlib`) from the package's library directory `.lake/build/lib`, found from this
module's own `.olean` on the search path (`buildLibDir`), or from the path in `$X86TAC_LIB` if
that is set.

**Without the library**, the default engine works, and asking for the engine `rust` or `native`,
or running a `native_tactic`, is an error that says the library is not there (`requireLoaded`):
never a silent fall back to the search, which on the proofs that need the engine does not end.

**Choosing the engine.** `set_option x86_refine.engine "native"`, or the environment variable
`X86_REFINE_ENGINE=native` (so that one module serves all engines); `"lean"` (the default) is the
tactic's own search. `"native"` first tries the native tactics, which align an equation's sides
by fingerprints and run the other steps with proof terms built natively, and where one fails goes
on in Lean; `"rust"` only takes the fingerprints from the library and builds the alignment in Lean,
which is slower.

**Terms** (`toSexp`). A proposition or number is written over the operations the library reads:
`Nat`, `Int` and `BitVec w` arithmetic, bitwise operations, shifts,
rotates by literals, `setWidth`, `signExtend`, `extractLsb'`, `++`, `toNat`, `toInt`, `ofNat`,
`msb`, comparisons, connectives and `if`. Any other subterm (a load `memLoad m a w`, a field
`fr.rsp`, a function's result) is an *atom*: a variable of its type, one per term (`Enc`), so that
two occurrences of one load are one value.
-/

namespace X86Proofs.Refine.Rust

open Lean Meta

/-- Which engine `x86_refine` decides with: `"lean"` (its own search), `"native"` (the native
tactics tried first, their proof terms built natively; Lean where one fails) or `"rust"` (alignment
by fingerprints, built in Lean). The environment variable `X86_REFINE_ENGINE` overrides it. -/
register_option x86_refine.engine : String := {
  defValue := "lean"
  descr := "which engine `x86_refine` decides with: \"lean\" (its own search), \"native\" (the \
    native tactics) or \"rust\" (alignment by fingerprints, in Lean); the last two need libx86tac.so"
}

/-- The engine's entry point: a request in, an answer out (S-expressions). The library defines
it; call it only once `load` succeeded. -/
@[extern "x86tac_run"] opaque runRaw (req : @& String) : String

/-- The package's library directory, `<package>/.lake/build/lib`, which holds `libx86tac.so`:
three levels above this module's own `.olean` on the search path
(`…/lib/lean/X86Proofs/Refine/Rust.olean`). So the library is found in this package's own build
directory wherever the package is (the working tree, a path dependency, a dependent's
`.lake/packages/x86proofs`), with no path compiled into the `.olean` and nothing read from the
environment or the working directory. `none`: the module is not on the search path. -/
def buildLibDir : IO (Option System.FilePath) := do
  let some olean ← (← Lean.searchPathRef.get).findModuleWithExt "olean" `X86Proofs.Refine.Rust
    | return none
  return olean.parent.bind (·.parent) |>.bind (·.parent) |>.bind (·.parent)

/-- The library's path: `buildLibDir`'s `libx86tac.so`; or `$X86TAC_LIB`, if set (another copy of
the library: nothing needs it). An error if neither is there, which says why the library is
missing. -/
def libPath : IO System.FilePath := do
  if let some p ← IO.getEnv "X86TAC_LIB" then
    unless ← System.FilePath.pathExists p do throw (.userError s!"X86TAC_LIB={p} does not exist")
    return p
  let some dir ← buildLibDir
    | throw (.userError "the module X86Proofs.Refine.Rust is not on Lean's search path, so its \
        package's build directory is unknown (run Lean through Lake: `lake build`, `lake env lean`)")
  let p := dir / "libx86tac.so"
  if ← p.pathExists then return p
  let status := dir / "x86tac.status"
  let why ← if ← status.pathExists then
      let s ← IO.FS.readFile status
      pure <| match s.splitOn "\n" with
        | "unavailable" :: reason => s!"it is unavailable:\n{"\n".intercalate reason |>.trimAscii}"
        | _ => s!"although {status} says `{s.trimAscii}`"
    else pure "it is not in the package's library directory (`X86TAC_LIB` may name another copy)"
  throw (.userError s!"{p} does not exist: {why}")

/-- The library, loaded (`.ok`), or why it is not (`.error`); `none` before the first try. -/
initialize loaded : IO.Ref (Option (Except String Unit)) ← IO.mkRef none

/-- Load the library once: `.ok`, or why it cannot be loaded. -/
def loadResult : IO (Except String Unit) := do
  if let some r ← loaded.get then return r
  let r ← try
      let p ← libPath
      Lean.loadDynlib p
      let v := runRaw "(version)"
      if v.startsWith "(x86tac" then pure (.ok ())
      else pure (.error s!"{p} is not this library: it answers {v}")
    catch e => pure (.error (toString e))
  loaded.set (some r)
  return r

/-- Whether the library is loaded (loading it at the first call). -/
def load : IO Bool := return (← loadResult).isOk

/-- The library loaded, or an error that says what needs it (`what`), why it is not there, and
what to do. -/
def requireLoaded (what : String) : IO Unit := do
  if let .error why ← loadResult then
    throw <| .userError s!"{what} needs the native library libx86tac.so, which is not available: \
      {why}\nThe default engine needs no library: `set_option x86_refine.engine \"lean\"`, with \
      X86_REFINE_ENGINE unset."

/-- `X86TAC_DEBUG=FILE`: a line appended to FILE at once (not to Lean's messages, which a killed
process loses), for following a run that runs out of memory. -/
def debug (msg : String) : IO Unit := do
  let some f ← IO.getEnv "X86TAC_DEBUG" | return
  let h ← IO.FS.Handle.mk f .append
  h.putStrLn msg
  h.flush

/-- Wall-clock time per named sub-step of one `x86_refine`, in nanoseconds, with the number of
runs: kept only while `X86TAC_DEBUG` is set (`timed`), written by `dumpTimers`. -/
initialize timers : IO.Ref (Array (String × Nat × Nat)) ← IO.mkRef #[]

/-- Whether sub-steps are timed: `X86TAC_DEBUG` is set (read once). -/
initialize timing : Bool ← (do return (← IO.getEnv "X86TAC_DEBUG").isSome : IO Bool)

/-- `x`, its wall-clock time added to the timer `label` when `X86TAC_DEBUG` is set (sub-steps
nested in one another are each counted in full). -/
@[specialize] def timed {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] [MonadFinally m] {α : Type}
    (label : String) (x : m α) : m α := do
  unless timing do return ← x
  let t0 ← (IO.monoNanosNow : BaseIO Nat)
  try x
  finally
    let dt := (← (IO.monoNanosNow : BaseIO Nat)) - t0
    (timers.modify fun ts =>
      match ts.findIdx? (·.1 == label) with
      | some i => ts.modify i fun (l, n, k) => (l, n + dt, k + 1)
      | none => ts.push (label, dt, 1) : BaseIO Unit)

/-- Write the timers to `X86TAC_DEBUG`'s file, in the order they first ran, and reset them. -/
def dumpTimers : IO Unit := do
  let ts ← timers.modifyGet fun ts => (ts, #[])
  for (l, n, k) in ts do
    debug s!"  time: {l}: {n / 1000000}.{(n / 100000) % 10} ms ({k} runs)"

/-- The engine asked for: `X86_REFINE_ENGINE`, else the option `x86_refine.engine`. -/
def engineChoice : CoreM String := do
  return (← IO.getEnv "X86_REFINE_ENGINE").getD (x86_refine.engine.get (← getOptions))

/-- Whether `x86_refine` decides with the native library here: the engine asked for is `rust` or
`native`. It is an error if that engine's library cannot be loaded (`requireLoaded`), and if the
engine asked for is none of `lean`, `rust` and `native`. -/
def enabled : CoreM Bool := do
  let choice ← engineChoice
  if choice == "lean" then return false
  unless choice == "rust" || choice == "native" do
    throwError "x86_refine: no engine \"{choice}\" (x86_refine.engine, or X86_REFINE_ENGINE): \
      \"lean\", \"rust\" or \"native\""
  requireLoaded s!"x86_refine's engine \"{choice}\""
  return true

/-- Whether the engine's native tactics build the proof terms they can (`X86Proofs/Native.lean`):
`x86_refine.engine "native"` (or `X86_REFINE_ENGINE=native`), the engine `rust` with an atom's
equation aligned natively first (`bv_align`). -/
def native : CoreM Bool := do
  return (← engineChoice) == "native"

/-! ### Writing terms -/

/-- An S-expression. -/
inductive Sexp where
  | atom (s : String)
  | list (xs : List Sexp)
  deriving Inhabited, BEq

namespace Sexp

partial def toStringAux : Sexp → String → String
  | atom s, acc => acc ++ s
  | list xs, acc =>
    let acc := acc.push '('
    let (acc, _) := xs.foldl (fun (acc, first) x =>
      (toStringAux x (if first then acc else acc.push ' '), false)) (acc, true)
    acc.push ')'

instance : ToString Sexp := ⟨fun s => toStringAux s ""⟩

def app (h : String) (xs : List Sexp) : Sexp := list (atom h :: xs)

/-- Parse an S-expression (the engine's answer), in one pass over its characters. -/
partial def parse (s : String) : Option Sexp := Id.run do
  let cs := s.toList.toArray
  let mut stack : Array (Array Sexp) := #[]
  let mut tok : Array Char := #[]
  let mut result : Option Sexp := none
  let flush (tok : Array Char) (stack : Array (Array Sexp)) (result : Option Sexp) :
      Array (Array Sexp) × Option Sexp :=
    if tok.isEmpty then (stack, result) else
    let a := atom (String.ofList tok.toList)
    match stack.back? with
    | some top => (stack.pop.push (top.push a), result)
    | none => (stack, some a)
  for c in cs do
    if c == '(' || c == ')' || c.isWhitespace then
      (stack, result) := flush tok stack result
      tok := #[]
      if c == '(' then stack := stack.push #[]
      else if c == ')' then
        let some top := stack.back? | return none
        stack := stack.pop
        let e := list top.toList
        match stack.back? with
        | some t => stack := stack.pop.push (t.push e)
        | none => result := some e
    else tok := tok.push c
  (stack, result) := flush tok stack result
  return result

def head? : Sexp → Option String
  | list (atom h :: _) => some h
  | _ => none

def args : Sexp → List Sexp
  | list (_ :: xs) => xs
  | _ => []

end Sexp

/-- The atoms of one encoding: each term not read as an operation, a variable `(v ID)` of its
sort. -/
structure Enc where
  atoms : Std.HashMap Expr Nat := {}
  /-- Each atom's sort. -/
  sorts : Array Sexp := #[]
  /-- The operations written so far, each once (`(ID TERM)` in `defs`, referred to as
  `(r ID)`): a term is written as the DAG it is, not unfolded into a tree (a hash round's value
  shares most of its parts). -/
  memo : Std.HashMap Expr Sexp := {}
  defs : Array Sexp := #[]

abbrev EncM := StateT Enc MetaM

/-- The engine's sort of a type: `nat`, `int`, `bool` (`Prop` or `Bool`), `(bv w)`. -/
def sortOf? (ty : Expr) : MetaM (Option Sexp) := do
  let ty ← whnfR (← instantiateMVars ty)
  if ty.isConstOf ``Nat then return some (.atom "nat")
  if ty.isConstOf ``Int then return some (.atom "int")
  if ty.isProp || ty.isConstOf ``Bool then return some (.atom "bool")
  if ty.isAppOfArity ``BitVec 1 then
    if let some w ← getNatValue? (← instantiateMVars ty.appArg!) then
      return some (.app "bv" [.atom (toString w)])
    if let some w := (← whnf ty.appArg!).rawNatLit? then
      return some (.app "bv" [.atom (toString w)])
  return none

/-- `e` as an atom: its variable, a new one the first time. `none` if its type is none of the
engine's sorts. -/
def atomOf (e : Expr) : EncM (Option Sexp) := do
  if let some i := (← get).atoms[e]? then return some (.app "v" [.atom (toString i)])
  let some s ← sortOf? (← inferType e) | return none
  let i := (← get).sorts.size
  modify fun st => { st with atoms := st.atoms.insert e i, sorts := st.sorts.push s }
  return some (.app "v" [.atom (toString i)])

/-- The width of a bit-vector term's type, if a literal. -/
def bvWidth? (e : Expr) : MetaM (Option Nat) := do
  let ty ← whnfR (← inferType e)
  unless ty.isAppOfArity ``BitVec 1 do return none
  getNatValue? (← instantiateMVars ty.appArg!)

/-- Whether `e`'s type is `Nat`, `Int`, a bit vector, `Prop` or `Bool`. -/
def kindOf (e : Expr) : MetaM String := do
  let ty ← whnfR (← inferType e)
  if ty.isConstOf ``Nat then return "nat"
  if ty.isConstOf ``Int then return "int"
  if ty.isAppOfArity ``BitVec 1 then return "bv"
  if ty.isConstOf ``Bool then return "boolv"
  if ty.isProp then return "prop"
  return "other"

mutual

/-- A term (a number, a bit vector, a `Bool` or a proposition) in the engine's language, its
other subterms atoms; `none` if a part has none of its sorts. -/
partial def toSexp (e : Expr) : EncM (Option Sexp) := do
  let e := e.consumeMData
  if let some r := (← get).memo[e]? then return some r
  if let some n := e.rawNatLit? then return some (.app "n" [.atom (toString n)])
  if let some n ← getNatValue? e then
    if (← kindOf e) == "nat" then return some (.app "n" [.atom (toString n)])
  if let some i ← getIntValue? e then return some (.app "i" [.atom (toString i)])
  if let some ⟨w, v⟩ ← getBitVecValue? e then
    return some (.app "b" [.atom (toString w), .atom (toString v.toNat)])
  if e.isConstOf ``True || e.isConstOf ``Bool.true then return some (.atom "true")
  if e.isConstOf ``False || e.isConstOf ``Bool.false then return some (.atom "false")
  if let some r ← op? e then
    -- an operation: defined once, referred to by its id
    let id := (← get).defs.size
    let ref := Sexp.app "r" [.atom (toString id)]
    modify fun st => { st with defs := st.defs.push (.list [.atom (toString id), r]),
                               memo := st.memo.insert e ref }
    return some ref
  -- a reducible definition (an `abbrev` of the UIR's) read through
  let e' ← whnfR e
  if e' != e then
    if let some r ← toSexp e' then
      modify fun st => { st with memo := st.memo.insert e r }
      return some r
  atomOf e

/-- `e`'s head as an operation of the engine, its arguments written; `none` if it is not one (or
an argument cannot be written). -/
partial def op? (e : Expr) : EncM (Option Sexp) := do
  let fn := e.getAppFn
  let some name := fn.constName? | return none
  let args := e.getAppArgs
  let n := args.size
  let sub (i : Nat) : EncM (Option Sexp) := do
    let some a := args[i]? | return none
    toSexp a
  let bin (h : String) (i j : Nat) : EncM (Option Sexp) := do
    let some a ← sub i | return none
    let some b ← sub j | return none
    return some (.app h [a, b])
  let natLit (i : Nat) : MetaM (Option Nat) := do
    let some a := args[i]? | return none
    getNatValue? (← instantiateMVars a)
  match name, n with
  | ``HAdd.hAdd, 6 | ``HSub.hSub, 6 | ``HMul.hMul, 6 | ``HDiv.hDiv, 6 | ``HMod.hMod, 6 =>
    let k ← kindOf e
    let h := match name, k with
      | ``HAdd.hAdd, "bv" => "add" | ``HSub.hSub, "bv" => "sub" | ``HMul.hMul, "bv" => "mul"
      | ``HDiv.hDiv, "bv" => "udiv" | ``HMod.hMod, "bv" => "umod"
      | ``HAdd.hAdd, _ => "nadd" | ``HSub.hSub, "nat" => "nsub" | ``HSub.hSub, _ => "isub"
      | ``HMul.hMul, _ => "nmul" | ``HDiv.hDiv, _ => "ndiv" | _, _ => "nmod"
    if k == "int" && (h == "ndiv" || h == "nmod") then return none
    bin h 4 5
  | ``HPow.hPow, 6 =>
    if (← kindOf e) != "nat" then return none
    let some b ← natLit 4 | return none
    let some k ← natLit 5 | return none
    return some (.app "npow" [.app "n" [.atom (toString b)], .app "n" [.atom (toString k)]])
  | ``HAnd.hAnd, 6 => if (← kindOf e) == "bv" then bin "band" 4 5 else return none
  | ``HOr.hOr, 6 => if (← kindOf e) == "bv" then bin "bor" 4 5 else return none
  | ``HXor.hXor, 6 => if (← kindOf e) == "bv" then bin "bxor" 4 5 else return none
  | ``Complement.complement, 3 => if (← kindOf e) == "bv" then
      return (← sub 2).map fun a => .app "bnot" [a] else return none
  | ``Neg.neg, 3 => if (← kindOf e) == "bv" then
      return (← sub 2).map fun a => .app "neg" [a] else return none
  | ``HShiftLeft.hShiftLeft, 6 | ``HShiftRight.hShiftRight, 6 =>
    unless (← kindOf e) == "bv" do return none
    let h := if name == ``HShiftLeft.hShiftLeft then "shl" else "lshr"
    let some a ← sub 4 | return none
    let k ← kindOf args[5]!
    unless k == "nat" || k == "bv" do return none
    let some b ← sub 5 | return none
    return some (.app h [a, b])
  | ``BitVec.sshiftRight, 3 =>
    let some a ← sub 1 | return none
    let some b ← sub 2 | return none
    return some (.app "ashr" [a, b])
  | ``BitVec.rotateLeft, 3 | ``BitVec.rotateRight, 3 =>
    let some k ← natLit 2 | return none
    let some a ← sub 1 | return none
    return some (.app (if name == ``BitVec.rotateLeft then "rotl" else "rotr")
      [a, .app "n" [.atom (toString k)]])
  | ``BitVec.setWidth, 3 | ``BitVec.zeroExtend, 3 | ``BitVec.signExtend, 3 =>
    let some w ← natLit 1 | return none
    let some a ← sub 2 | return none
    return some (.app (if name == ``BitVec.signExtend then "sext" else "setw") [.atom (toString w), a])
  | ``BitVec.extractLsb', 4 =>
    let some s ← natLit 1 | return none
    let some l ← natLit 2 | return none
    let some a ← sub 3 | return none
    return some (.app "extract" [.atom (toString s), .atom (toString l), a])
  | ``HAppend.hAppend, 6 => if (← kindOf e) == "bv" then bin "append" 4 5 else return none
  | ``BitVec.toNat, 2 => return (← sub 1).map fun a => .app "tonat" [a]
  | ``BitVec.toInt, 2 => return (← sub 1).map fun a => .app "toint" [a]
  | ``BitVec.ofNat, 2 =>
    let some w ← natLit 0 | return none
    return (← sub 1).map fun a => .app "ofnat" [.atom (toString w), a]
  | ``BitVec.msb, 2 => return (← sub 1).map fun a => .app "msb" [a]
  | ``BitVec.getLsbD, 3 =>
    let some i ← natLit 2 | return none
    return (← sub 1).map fun a => .app "getlsb" [a, .atom (toString i)]
  | ``BitVec.slt, 3 => bin "slt" 1 2
  | ``BitVec.sle, 3 => bin "sle" 1 2
  | ``BitVec.ult, 3 => bin "lt" 1 2
  | ``BitVec.ule, 3 => bin "le" 1 2
  | ``Eq, 3 | ``Ne, 3 =>
    let k ← kindOf args[1]!
    unless k == "nat" || k == "int" || k == "bv" || k == "boolv" || k == "prop" do return none
    bin (if name == ``Eq then "eq" else "ne") 1 2
  | ``BEq.beq, 4 | ``bne, 4 =>
    let k ← kindOf args[2]!
    unless k == "nat" || k == "int" || k == "bv" || k == "boolv" do return none
    let some r ← bin "eq" 2 3 | return none
    return some (if name == ``BEq.beq then r else .app "lnot" [r])
  | ``LE.le, 4 | ``LT.lt, 4 | ``GE.ge, 4 | ``GT.gt, 4 =>
    let k ← kindOf args[2]!
    unless k == "nat" || k == "int" || k == "bv" do return none
    match name with
    | ``LE.le => bin "le" 2 3
    | ``LT.lt => bin "lt" 2 3
    | ``GE.ge => bin "le" 3 2
    | _ => bin "lt" 3 2
  | ``And, 2 => bin "land" 0 1
  | ``Or, 2 => bin "lor" 0 1
  | ``Not, 1 => return (← sub 0).map fun a => .app "lnot" [a]
  | ``Iff, 2 => bin "iff" 0 1
  | ``and, 2 => bin "land" 0 1
  | ``or, 2 => bin "lor" 0 1
  | ``not, 1 => return (← sub 0).map fun a => .app "lnot" [a]
  | ``Decidable.decide, 2 => sub 0
  | ``ite, 5 =>
    let some c ← sub 1 | return none
    let some a ← sub 3 | return none
    let some b ← sub 4 | return none
    return some (.app "ite" [c, a, b])
  | ``min, 4 => if (← kindOf e) == "nat" then bin "nmin" 2 3 else return none
  | ``max, 4 => if (← kindOf e) == "nat" then bin "nmax" 2 3 else return none
  | ``Nat.succ, 1 => return (← sub 0).map fun a => .app "nadd" [a, .app "n" [.atom "1"]]
  | _, _ => return none

end

/-! ### Fingerprints -/

/-- Fingerprints of `es` and their subterms: each evaluated on random values of its atoms, several
times, by the engine, its values hashed. Two terms with different
fingerprints differ; two with equal ones very likely do not. A subterm the engine does not read has
none. -/
def fingerprints (es : Array Expr) (samples : Nat := 6) : MetaM (Std.HashMap Expr UInt64) := do
  let mut enc : Enc := {}
  for e in es do
    let (_, enc') ← (toSexp (← instantiateMVars e)).run enc
    enc := enc'
  let vars := enc.sorts.toList.zipIdx.map fun (s, i) => Sexp.list [.atom (toString i), s]
  let req := Sexp.app "fingerprint" [.app "samples" [.atom (toString samples)], .app "vars" vars,
    .app "defs" enc.defs.toList]
  let some r := Sexp.parse (runRaw (toString req)) | return {}
  let read (s : Sexp) : Std.HashMap String UInt64 :=
    s.args.foldl (init := {}) fun m x => match x with
      | .list [.atom k, .atom h] => match h.toNat? with
        | some n => m.insert k n.toUInt64
        | none => m
      | _ => m
  let (vh, dh) := match r with
    | .list [vs, ds] => (read vs, read ds)
    | _ => ({}, {})
  let mut out : Std.HashMap Expr UInt64 := {}
  for (e, ref) in enc.memo do
    if let .list [.atom "r", .atom id] := ref then
      if let some h := dh[id]? then out := out.insert e h
    if let .list [.atom "v", .atom id] := ref then
      if let some h := vh[id]? then out := out.insert e h
  for (e, i) in enc.atoms do
    if let some h := vh[toString i]? then out := out.insert e h
  return out

end X86Proofs.Refine.Rust
