import X86Proofs.VM.Frame

/-!
# The ABI's shape of the registers through an execution

A function's contract with a frame asks, at its entry, that each System V argument register hold
a 64-bit value (`FrameInfo.entryAtoms`), but gives back, at its return, only RSP, DF, the preserved
registers and the FP state (`FrameInfo.doneAtoms`). So a caller that makes two calls in a row
cannot meet the second callee's entry atoms from the first callee's contract alone: nothing says
that the registers the first callee clobbered (RCX, RDX, R8, R9, ...) still hold 64-bit values. Nor
does an entry atom state RAX, R10 or R11.

This file closes that gap for any image whose blocks keep the registers' widths, without changing
the VM:

- `AbiShape args`: the widths System V's calls and returns fix: registers 0–15 of `args` are 64-bit
  values, DF (22) 1-bit, MXCSR (39) 32-bit, the x87 tag and control words (50, 51) 16-bit. Widths
  only, never values: DF's value is not invariant across blocks (a block may `std`), and the frame
  atoms already state DF clear and the floating-point controls' values (`doneAtoms`,
  `fpPreserved`).
- `Image.PreservesAbiShape img`: every block of every function of `img`, run from arguments with
  `AbiShape`, transfers with `AbiShape` (`TransferWidths`), whatever the memory. A consumer proves
  it per image, a block at a time.
- `Thread.Exec.abiShape`: in such an image, an execution entered with `AbiShape` returns with
  `AbiShape`, through jumps, calls (also through a pointer, `dynArgs`), returns and dynamic edges
  (`widthOutcome_blockStep`, `widthOutcome_transfer`).
- `Satisfies.withAbiShape`: a contract `S` the function satisfies gives `S.withAbiShape`, the same
  contract asking `AbiShape` at the entry and giving it at the return, from the execution witness
  the contract already has. `FnCore.withAbiShape` is the same for a frame contract's core
  (`Satisfies.framed_of_withAbiShape`), the form a registered frame contract states
  (`<F>_satisfies_framed`) and `x86_call` takes.
- `abiShape_regsOf`: a machine state's registers have `AbiShape`, so the first entry from the
  machine meets it.

`tools/lift --widths` proves `Image.PreservesAbiShape` of a lifted image
(`tools/lift/vm_widths.py`):
- `transfer_widths hw`, after `rw [b<k>_eval]`, closes a block's `TransferWidths` from its step
  equation's right side: it splits each condition (`transferWidths_ite`, `transferWidths_dite`)
  and at each jump, call or return gives each register of the shape of the argument vector literal
  as a value literal of its width (`rfl`) or the block's own argument (`hw`'s field),
  `abiShape_ofList`. It builds the proof term directly, with no `simp`, and states only the right
  side's own subterms, so that the kernel's check costs about what the step equation's statement
  does.
- `Func.BlocksFrom`: a function's blocks a step at a time (`cons`: block `k`'s body by the kernel;
  `nil`: `blocks_past`), so that no proof splits on them; `BlockWidths` is what each block gives.
- `Image.ofList.preservesAbiShape`: a generated image's certificate, an entry at a time
  (`Entry.PreservesAbiShape`).

`abi_shape` closes `AbiShape A` for a vector literal `A` whose registers of the shape are value
literals of their widths or registers of a hypothesis `AbiShape v` (`Widths.shapeProof?`, which
`x86_call` and `x86_ret` use for a contract with the shape, `VM/Refine/XCall.lean`).

And `tools/lift --keeps` the registers each block keeps: `TransferKeeps ks v t`, each register of
`ks` at the transfer `v`'s own (`KeepsArgs`), by `transfer_keeps` (`KeepsAll`, a register at a time,
each by `rfl` on the argument vector literal).
-/

namespace X86Proofs.VM
open X86 X86.Machine X86.UserProcess X86Proofs CFG Lift

variable {σ : Type}

/-- **The ABI's shape** of a vector of registers `args` (a block's arguments, a call's, a return's
values): the general-purpose registers (numbers 0–15) are 64-bit values, DF (22) a 1-bit one, MXCSR
(39) a 32-bit one, the x87 tag and control words (50, 51) 16-bit ones. Widths only: the frame atoms
state the values the ABI fixes (`FrameInfo.entryAtoms`, `FrameInfo.doneAtoms`). -/
structure AbiShape {n : Nat} (args : Values Value n) : Prop where
  /-- The general-purpose registers are 64 bits wide. -/
  gpr : ∀ i, i < 16 → ∀ hn : i < n, (args[i]).width = 64
  /-- DF is 1 bit wide. -/
  df : ∀ hn : 22 < n, (args[22]).width = 1
  /-- MXCSR is 32 bits wide. -/
  mxcsr : ∀ hn : 39 < n, (args[39]).width = 32
  /-- The x87 tag word is 16 bits wide. -/
  ftw : ∀ hn : 50 < n, (args[50]).width = 16
  /-- The x87 control word is 16 bits wide. -/
  fcw : ∀ hn : 51 < n, (args[51]).width = 16

/-- `AbiShape` of a lifted location's registers, register by register. -/
theorem AbiShape.of_get {args : Values Value Reg.count}
    (h0 : args[0].width = 64) (h1 : args[1].width = 64) (h2 : args[2].width = 64)
    (h3 : args[3].width = 64) (h4 : args[4].width = 64) (h5 : args[5].width = 64)
    (h6 : args[6].width = 64) (h7 : args[7].width = 64) (h8 : args[8].width = 64)
    (h9 : args[9].width = 64) (h10 : args[10].width = 64) (h11 : args[11].width = 64)
    (h12 : args[12].width = 64) (h13 : args[13].width = 64) (h14 : args[14].width = 64)
    (h15 : args[15].width = 64) (h22 : args[22].width = 1) (h39 : args[39].width = 32)
    (h50 : args[50].width = 16) (h51 : args[51].width = 16) : AbiShape args := by
  refine ⟨fun i hi hn => ?_, fun _ => h22, fun _ => h39, fun _ => h50, fun _ => h51⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7
  | 8, _ => exact h8
  | 9, _ => exact h9
  | 10, _ => exact h10
  | 11, _ => exact h11
  | 12, _ => exact h12
  | 13, _ => exact h13
  | 14, _ => exact h14
  | 15, _ => exact h15
  | _ + 16, hi => omega

/-- Thread `t` was entered at a block of `img` with arguments that have `AbiShape`. -/
def WidthEntry (img : Image σ) (t : Thread σ) : Prop :=
  ∃ f b args m stack, Thread.enter img f b args m stack = some t ∧ AbiShape args

/-- A block step's outcome keeps the shape: the next thread was entered with `AbiShape`, or the
output has it; a stuck or kernel outcome asks nothing. -/
def WidthOutcome (img : Image σ) : Thread.Outcome σ → Prop
  | .next t => WidthEntry img t
  | .done o => AbiShape o.values
  | _ => True

/-- A block's transfer keeps the shape: the arguments of its jump or call, or its returned values,
have `AbiShape`. -/
def TransferWidths : Transfer Value σ Target Target.sig Reg.count → Prop
  | .jump loc => AbiShape loc.arguments
  | .call loc _ => AbiShape loc.arguments
  | .returned o => AbiShape o.values
  | .stuck => True

/-- The registers `ks` of `args` are `v`'s, the block's own arguments. -/
def KeepsArgs {n : Nat} (ks : List (Fin Reg.count)) (v : Values Value Reg.count)
    (args : Values Value n) : Prop :=
  ∀ r ∈ ks, ∀ h : r.val < n, args[r.val] = v[r]

/-- A block run from arguments `v` keeps the registers `ks`: at its jump or call, or its return, each
one's value is `v`'s (a block's `b<k>_keeps`, which `tools/lift --keeps` writes, with `ks` the
registers no instruction of the block writes). -/
def TransferKeeps (ks : List (Fin Reg.count)) (v : Values Value Reg.count) :
    Transfer Value σ Target Target.sig Reg.count → Prop
  | .jump loc => KeepsArgs ks v loc.arguments
  | .call loc _ => KeepsArgs ks v loc.arguments
  | .returned o => KeepsArgs ks v o.values
  | .stuck => True

/-- A jump or call through a pointer passes on the registers but the target's: their shape too. -/
theorem abiShape_dynArgs {args : Values Value (Reg.count + 1)} (h : AbiShape args) :
    AbiShape (dynArgs args) := by
  refine ⟨fun i hi hn => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · simpa only [dynArgs, Vector.getElem_pop'] using h.gpr i hi (by omega)
  · simpa only [dynArgs, Vector.getElem_pop'] using h.df (by decide)
  · simpa only [dynArgs, Vector.getElem_pop'] using h.mxcsr (by decide)
  · simpa only [dynArgs, Vector.getElem_pop'] using h.ftw (by decide)
  · simpa only [dynArgs, Vector.getElem_pop'] using h.fcw (by decide)

/-! ### A block's certificate, from its step equation (`transfer_widths`) -/

/-- A transfer chosen by a condition keeps the shape if both choices do. -/
theorem transferWidths_ite {c : Prop} [inst : Decidable c]
    {a b : Transfer Value σ Target Target.sig Reg.count}
    (ha : TransferWidths a) (hb : TransferWidths b) : TransferWidths (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- A transfer chosen by a condition it depends on keeps the shape if both choices do. -/
theorem transferWidths_dite {c : Prop} [inst : Decidable c]
    {a : c → Transfer Value σ Target Target.sig Reg.count}
    {b : ¬c → Transfer Value σ Target Target.sig Reg.count}
    (ha : ∀ h, TransferWidths (a h)) (hb : ∀ h, TransferWidths (b h)) :
    TransferWidths (if h : c then a h else b h) := by
  split
  · exact ha _
  · exact hb _

/-- An argument vector literal (`cfg_eval`'s, `Vector.mk` of a list) has `AbiShape` when its first
sixteen values are 64 bits wide, its 23rd 1 bit, its 40th 32 bits and its 51st and 52nd 16 bits.
`transfer_widths` names each of its first 52 values, so that the kernel reads none off the list. -/
theorem abiShape_ofList {n : Nat}
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24
      e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41 e42 e43 e44 e45 e46
      e47 e48 e49 e50 e51 : Value) (rest : List Value)
    (h : (e0 :: e1 :: e2 :: e3 :: e4 :: e5 :: e6 :: e7 :: e8 :: e9 :: e10 :: e11 :: e12 :: e13 ::
      e14 :: e15 :: e16 :: e17 :: e18 :: e19 :: e20 :: e21 :: e22 :: e23 :: e24 :: e25 :: e26 ::
      e27 :: e28 :: e29 :: e30 :: e31 :: e32 :: e33 :: e34 :: e35 :: e36 :: e37 :: e38 :: e39 ::
      e40 :: e41 :: e42 :: e43 :: e44 :: e45 :: e46 :: e47 :: e48 :: e49 :: e50 :: e51 ::
      rest).toArray.size = n)
    (h0 : e0.width = 64) (h1 : e1.width = 64) (h2 : e2.width = 64) (h3 : e3.width = 64)
    (h4 : e4.width = 64) (h5 : e5.width = 64) (h6 : e6.width = 64) (h7 : e7.width = 64)
    (h8 : e8.width = 64) (h9 : e9.width = 64) (h10 : e10.width = 64) (h11 : e11.width = 64)
    (h12 : e12.width = 64) (h13 : e13.width = 64) (h14 : e14.width = 64)
    (h15 : e15.width = 64) (h22 : e22.width = 1) (h39 : e39.width = 32) (h50 : e50.width = 16)
    (h51 : e51.width = 16) :
    AbiShape (Vector.mk (e0 :: e1 :: e2 :: e3 :: e4 :: e5 :: e6 :: e7 :: e8 :: e9 :: e10 :: e11 ::
      e12 :: e13 :: e14 :: e15 :: e16 :: e17 :: e18 :: e19 :: e20 :: e21 :: e22 :: e23 :: e24 ::
      e25 :: e26 :: e27 :: e28 :: e29 :: e30 :: e31 :: e32 :: e33 :: e34 :: e35 :: e36 :: e37 ::
      e38 :: e39 :: e40 :: e41 :: e42 :: e43 :: e44 :: e45 :: e46 :: e47 :: e48 :: e49 :: e50 ::
      e51 :: rest).toArray h) := by
  refine ⟨fun i hi hn => ?_, fun _ => h22, fun _ => h39, fun _ => h50, fun _ => h51⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7
  | 8, _ => exact h8
  | 9, _ => exact h9
  | 10, _ => exact h10
  | 11, _ => exact h11
  | 12, _ => exact h12
  | 13, _ => exact h13
  | 14, _ => exact h14
  | 15, _ => exact h15
  | _ + 16, hi => omega

namespace Widths

/-- `hp`, its proof naming the hypothesis `h` it does not need (`transfer_widths`: a block that
passes on no argument register of the block's own, so that the generated statement's hypothesis is
not reported unused). -/
theorem withHyp {p q : Prop} (_h : q) (hp : p) : p := hp

open Lean Meta Elab Tactic

/-- A natural number literal's value: `OfNat.ofNat n` or a raw literal. -/
def natLit? (e : Expr) : Option Nat :=
  e.nat? <|> e.rawNatLit?

/-- The registers of the ABI's shape (`AbiShape`), by number, each with its width. -/
def shapeRegs : List (Nat × Nat) :=
  (List.range 16).map (·, 64) ++ [(22, 1), (39, 32), (50, 16), (51, 16)]

/-- The width the ABI's shape gives register `j`, if it states it. -/
def shapeWidth? (j : Nat) : Option Nat :=
  (shapeRegs.find? (·.1 == j)).map (·.2)

/-- A proof of `(v[j]).width = w` from `hw : AbiShape v` (`v` of `n` registers; `j` the index
expression, of value `jv`; `hn : j < n`): `hw`'s field of register `j`, when the shape gives it
width `w`. -/
def fieldProof (n v hw j : Expr) (jv w : Nat) (hn : Expr) : MetaM (Option Expr) := do
  unless shapeWidth? jv == some w do return none
  if jv < 16 then
    let hi ← mkDecideProof (← mkLt j (mkNatLit 16))
    return some (mkAppN (mkConst ``AbiShape.gpr) #[n, v, hw, j, hi, hn])
  let f := match jv with
    | 22 => ``AbiShape.df
    | 39 => ``AbiShape.mxcsr
    | 50 => ``AbiShape.ftw
    | _ => ``AbiShape.fcw
  return some (mkAppN (mkConst f) #[n, v, hw, hn])

/-- A proof of `e.width = w` for a value `e` of an argument vector literal (register `i`): `rfl`
for a value literal (`⟨w, bits⟩`), `hw`'s field for argument `j` of the block (`v[j]`,
`hw : AbiShape v`, `n` its register count) when the shape gives `j` width `w`, else `rfl` if the
elaborator finds `e.width` to be `w`. Sets `used` when it names `hw`. -/
def widthProof (n hw v : Expr) (used : IO.Ref Bool) (i w : Nat) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  let litW := mkNatLit w
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) litW
  if e.isAppOfArity ``Value.mk 2 then
    if natLit? (e.getArg! 0) == some w then return refl
  if e.isAppOfArity ``GetElem.getElem 8 && e.getArg! 5 == v then
    if let some jv := natLit? (e.getArg! 6) then
      if let some p ← fieldProof n v hw (e.getArg! 6) jv w (e.getArg! 7) then
        used.set true
        return p
  if ← isDefEq (mkApp (mkConst ``Value.width) e) litW then return refl
  throwError "transfer_widths: register {i} is not {w} bit{if w == 1 then "" else "s"} wide:\
    {indentExpr e}"

/-- `e` with its leading `let`s and `have`s instantiated (a long list literal elaborated from
source, `%[…]`, is a chain of `have`s) and its metadata dropped. -/
partial def zetaHead (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ val body _ => zetaHead (body.instantiate1 val)
  | e => e

/-- The first `k` elements of a list literal (its `have`s instantiated), and the list after them;
`none` if it has fewer. -/
def listPrefix? (l : Expr) (k : Nat) : Option (Array Expr × Expr) := Id.run do
  let mut l := zetaHead l
  let mut es := #[]
  while es.size < k && l.isAppOfArity ``List.cons 3 do
    es := es.push (l.getArg! 1)
    l := zetaHead (l.getArg! 2)
  return if es.size == k then some (es, l) else none

/-- A proof of `AbiShape args` for the arguments of a transfer: `hw` if they are `v`, else
`abiShape_ofList` of their literal's first 52 values, those of the shape by `widthProof`. Sets
`used` when it names `hw`. -/
partial def argsProof (n hw v : Expr) (used : IO.Ref Bool) (args : Expr) : MetaM Expr := do
  let args := zetaHead args
  if args == v then
    used.set true
    return hw
  if args.isAppOfArity ``Vector.mk 4 then
    let arr := zetaHead (args.getArg! 2)
    if arr.isAppOfArity ``List.toArray 2 then
      if let some (es, rest) := listPrefix? (arr.getArg! 1) 52 then
        let mut ps := #[]
        for (j, w) in shapeRegs do
          ps := ps.push (← widthProof n hw v used j w es[j]!)
        return mkAppN (mkConst ``abiShape_ofList)
          (#[args.getArg! 1] ++ es ++ #[rest, args.getArg! 3] ++ ps)
  let args' ← whnfR args
  if args' != args then return ← argsProof n hw v used args'
  throwError "transfer_widths: arguments it does not know:{indentExpr args}"

/-- A proof of `TransferWidths t` for a step equation's right side `t`: through its `let`s, a
`transferWidths_ite` or `transferWidths_dite` at each condition, `True` when stuck, and at a jump,
a call or a return `argsProof` of its arguments or values. Each proof states only `t`'s own
subterms, so that the kernel checks it without evaluating anything. Sets `used` when it names
`hw`. -/
partial def transferProof (n hw v : Expr) (used : IO.Ref Bool) (t : Expr) : MetaM Expr := do
  let t := zetaHead t
  if t.isAppOfArity ``ite 5 then
    let σ := (t.getArg! 0).getArg! 1
    return mkAppN (mkConst ``transferWidths_ite)
      #[σ, t.getArg! 1, t.getArg! 2, t.getArg! 3, t.getArg! 4,
        ← transferProof n hw v used (t.getArg! 3), ← transferProof n hw v used (t.getArg! 4)]
  if t.isAppOfArity ``dite 5 then
    let σ := (t.getArg! 0).getArg! 1
    let c := t.getArg! 1
    let a := t.getArg! 3
    let b := t.getArg! 4
    let pa ← withLocalDeclD `h c fun h => do
      mkLambdaFVars #[h] (← transferProof n hw v used (a.beta #[h]))
    let pb ← withLocalDeclD `h (mkNot c) fun h => do
      mkLambdaFVars #[h] (← transferProof n hw v used (b.beta #[h]))
    return mkAppN (mkConst ``transferWidths_dite) #[σ, c, t.getArg! 2, a, b, pa, pb]
  if t.isAppOfArity ``Transfer.stuck 5 then return mkConst ``True.intro
  if t.isAppOfArity ``Transfer.jump 6 || t.isAppOfArity ``Transfer.call 7 then
    let loc ← whnfR (t.getArg! 5)
    if loc.isAppOfArity ``Location.mk 7 then return ← argsProof n hw v used (loc.getArg! 5)
  if t.isAppOfArity ``Transfer.returned 6 then
    let o ← whnfR (t.getArg! 5)
    if o.isAppOfArity ``Output.mk 6 then return ← argsProof n hw v used (o.getArg! 3)
  let t' ← whnfR t
  if t' != t then return ← transferProof n hw v used t'
  throwError "transfer_widths: a transfer it does not know:{indentExpr t}"

/-- `transfer_widths hw` closes `TransferWidths t`, `t` a step equation's right side (after
`rw [b<k>_eval]`) and `hw : AbiShape v` for the block's arguments `v`: each condition split, each
register of the shape of each jump, call or return a value literal of its width or one of `v`'s
(`transferProof`). It builds the proof directly, with no `simp`, so that its time is the kernel's
check of the right side, about the step equation's own. -/
elab "transfer_widths " hw:term : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let_expr TransferWidths _ t := ty
    | throwError "transfer_widths: the goal is not `TransferWidths _`:{indentExpr ty}"
  let hw ← elabTerm hw none
  let hwTy ← instantiateMVars (← inferType hw)
  let_expr AbiShape n v := hwTy | throwError "transfer_widths: {hw} is not `AbiShape _`"
  -- whether the proof names `hw`, tracked as it is built: a traversal of the proof would visit
  -- the right side's shared subterms once per occurrence
  let used ← IO.mkRef false
  let pf ← transferProof n hw v used t
  goal.assign (if ← used.get then pf else mkApp4 (mkConst ``withHyp) ty hwTy hw pf)
  replaceMainGoal []

/-! ### The shape of a vector literal, from hypotheses (`abi_shape`) -/

/-- The elements of a vector literal `Vector.mk (List.toArray l) h` or `Vector.mk (Array.mk l) h`
(its `have`s instantiated), `l` a list literal; `none` for another term. -/
def vectorElems? (v : Expr) : MetaM (Option (Array Expr)) := do
  let v := zetaHead (← instantiateMVars v)
  unless v.isAppOfArity ``Vector.mk 4 do return none
  let arr := zetaHead (v.getArg! 2)
  unless arr.isAppOfArity ``List.toArray 2 || arr.isAppOfArity ``Array.mk 2 do return none
  let mut l := zetaHead (arr.getArg! 1)
  let mut es := #[]
  repeat
    if l.isAppOfArity ``List.cons 3 then
      es := es.push (zetaHead (l.getArg! 1))
      l := zetaHead (l.getArg! 2)
    else if l.isAppOfArity ``List.nil 1 then
      break
    else
      return none
  return some es

/-- The local hypotheses `h : AbiShape v`: each one's proof, its register count `n` and `v`. -/
def shapeHyps : MetaM (Array (Expr × Expr × Expr)) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity ``AbiShape 2 then out := out.push (d.toExpr, ty.getArg! 0, ty.getArg! 1)
  return out

/-- **A proof of `AbiShape A`** from the context: a hypothesis `AbiShape A`, else
`AbiShape.of_get` (`A` a lifted location's registers), each register of the shape, element `e` of
`A` (a vector literal), by the first of these that has the register's type: `rfl` for a value
literal of its width; the field of a hypothesis `h : AbiShape v` for `e` a register `v[j]` of it or
an element of `v`'s literal at a register `j` of the same width (the same register first); `rfl`
when the elaborator finds `A`'s register to have its width. `.error` lists the registers it finds
nothing for. -/
def shapeProof? (A : Expr) : MetaM (Except (List Nat) Expr) := do
  let A ← instantiateMVars A
  let hyps ← shapeHyps
  for (h, _, v) in hyps do
    if v == A then return .ok h
  let all := shapeRegs.map (·.1)
  let es := (← vectorElems? A).getD #[]
  let mut lits : Array (Expr × Expr × Expr × Array Expr) := #[]
  for (h, n, v) in hyps do
    if let some vs ← vectorElems? v then lits := lits.push (h, n, v, vs)
  let f := mkConst ``AbiShape.of_get
  -- `A` a lifted location's registers, the type of `AbiShape.of_get`'s `args`
  unless ← isDefEq (← inferType A) (← inferType f).bindingDomain! do return .error all
  let ty ← instantiateForall (← inferType f) #[A]
  let (ms, _, _) ← forallMetaTelescope ty
  let mut missing := []
  for ((i, w), m) in shapeRegs.zip ms.toList do
    let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit w)
    let mut cands := #[]
    if let some e := es[i]? then
      let e := e.consumeMData
      if e.isAppOfArity ``Value.mk 2 && natLit? (e.getArg! 0) == some w then
        cands := cands.push refl
      if e.isAppOfArity ``GetElem.getElem 8 then
        if let some jv := natLit? (e.getArg! 6) then
          for (h, n, v) in hyps do
            if e.getArg! 5 == v then
              if let some p ← fieldProof n v h (e.getArg! 6) jv w (e.getArg! 7) then
                cands := cands.push p
      for (h, n, v, vs) in lits do
        for j in i :: all.filter (· != i) do
          if vs[j]? == some e then
            let hn ← mkDecideProof (← mkLt (mkNatLit j) n)
            if let some p ← fieldProof n v h (mkNatLit j) j w hn then cands := cands.push p
    cands := cands.push refl
    let mty ← m.mvarId!.getType
    let mut ok := false
    for p in cands do
      if ← isDefEq mty (← inferType p) then
        m.mvarId!.assign p
        ok := true
        break
    unless ok do missing := missing ++ [i]
  unless missing.isEmpty do return .error missing
  return .ok (← instantiateMVars (mkAppN f (#[A] ++ ms)))

/-- The registers of the ABI's shape, by name (`shapeProof?`'s message). -/
def shapeRegName (r : Nat) : String :=
  match r with
  | 0 => "RAX" | 1 => "RCX" | 2 => "RDX" | 3 => "RBX" | 4 => "RSP" | 5 => "RBP" | 6 => "RSI"
  | 7 => "RDI" | 8 => "R8" | 9 => "R9" | 10 => "R10" | 11 => "R11" | 12 => "R12" | 13 => "R13"
  | 14 => "R14" | 15 => "R15" | 22 => "DF" | 39 => "MXCSR" | 50 => "FTW" | 51 => "FCW"
  | r => s!"register {r}"

/-- Close `g : AbiShape A` by `shapeProof?`, or fail naming the registers whose width is not known,
`who` the tactic that asks. -/
def closeShape (who : String) (g : MVarId) : MetaM Unit := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOfArity ``AbiShape 2 do
    throwError "{who}: the goal is not `AbiShape _`:{indentExpr ty}"
  match ← shapeProof? (ty.getArg! 1) with
  | .ok pf => g.assign pf
  | .error rs =>
    throwError "{who}: no width for {", ".intercalate (rs.map shapeRegName)} of the ABI's shape \
      (`AbiShape`): no value literal of the register's width, and no hypothesis `AbiShape v` with \
      the register (a contract states its entry shape with `FnCore.withAbiShape`)"

end Widths

open Lean Elab Tactic in
/-- `abi_shape` closes `AbiShape A`, `A` a vector literal of a lifted location's registers, each
register of the shape a value literal of its width or a register of a hypothesis `AbiShape v`
(`Widths.shapeProof?`); its error names the registers whose width it does not know. -/
elab "abi_shape" : tactic => do
  Widths.closeShape "abi_shape" (← getMainGoal)
  replaceMainGoal []

/-! ### A block's kept registers, from its step equation (`transfer_keeps`) -/

/-- `KeepsArgs`, a register at a time (`transfer_keeps`' proofs). -/
def KeepsAll {n : Nat} (v : Values Value Reg.count) (args : Values Value n) :
    List (Fin Reg.count) → Prop
  | [] => True
  | r :: ks => (∀ h : r.val < n, args[r.val] = v[r]) ∧ KeepsAll v args ks

/-- The first register kept, and the others. -/
theorem KeepsAll.cons {n : Nat} {v : Values Value Reg.count} {args : Values Value n}
    {r : Fin Reg.count} {ks : List (Fin Reg.count)} (h : ∀ hr : r.val < n, args[r.val] = v[r])
    (t : KeepsAll v args ks) : KeepsAll v args (r :: ks) :=
  ⟨h, t⟩

/-- Each register kept, a register at a time. -/
theorem KeepsAll.keepsArgs {n : Nat} {v : Values Value Reg.count} {args : Values Value n} :
    ∀ {ks : List (Fin Reg.count)}, KeepsAll v args ks → KeepsArgs ks v args
  | [], _ => fun _ hr => absurd hr List.not_mem_nil
  | _ :: _, ⟨h, t⟩ => fun r' hr' => by
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact h
    · exact t.keepsArgs r' hr'

/-- The block's own arguments keep every register. -/
theorem keepsArgs_self (ks : List (Fin Reg.count)) (v : Values Value Reg.count) :
    KeepsArgs ks v v :=
  fun _ _ _ => rfl

/-- A transfer chosen by a condition keeps the registers if both choices do. -/
theorem transferKeeps_ite {ks : List (Fin Reg.count)} {v : Values Value Reg.count} {c : Prop}
    [inst : Decidable c] {a b : Transfer Value σ Target Target.sig Reg.count}
    (ha : TransferKeeps ks v a) (hb : TransferKeeps ks v b) :
    TransferKeeps ks v (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- A transfer chosen by a condition it depends on keeps the registers if both choices do. -/
theorem transferKeeps_dite {ks : List (Fin Reg.count)} {v : Values Value Reg.count} {c : Prop}
    [inst : Decidable c] {a : c → Transfer Value σ Target Target.sig Reg.count}
    {b : ¬c → Transfer Value σ Target Target.sig Reg.count}
    (ha : ∀ h, TransferKeeps ks v (a h)) (hb : ∀ h, TransferKeeps ks v (b h)) :
    TransferKeeps ks v (if h : c then a h else b h) := by
  split
  · exact ha _
  · exact hb _

namespace Keeps

open Lean Meta Elab Tactic Widths

/-- The first `limit` elements of a list literal (all by default) and, for each, the list from it
on (a long literal's `have`s instantiated, a definition unfolded). -/
partial def listCells (l : Expr) (limit : Nat := 1000000) : MetaM (Array (Expr × Expr)) := do
  let mut l := zetaHead l
  let mut out := #[]
  repeat
    if out.size ≥ limit then
      break
    if l.isAppOfArity ``List.cons 3 then
      out := out.push (l.getArg! 1, l)
      l := zetaHead (l.getArg! 2)
    else if l.isAppOfArity ``List.nil 1 then
      break
    else
      let l' ← whnfD l
      if l' == l then throwError "transfer_keeps: not a list literal:{indentExpr l}"
      l := zetaHead l'
  return out

/-- A proof of `KeepsArgs ks v args` for the arguments of a transfer (`cells`, `ks`'s elements
and the list from each on): `keepsArgs_self` if they are `v`, else each kept register's value in
the literal `args` is `v`'s, by `rfl`. -/
def argsProof (ks : Expr) (cells : Array (Expr × Expr)) (v args : Expr) : MetaM Expr := do
  let args := zetaHead args
  if args == v then return mkApp2 (mkConst ``keepsArgs_self) ks v
  let arr := zetaHead (args.getArg! 2)
  unless args.isAppOfArity ``Vector.mk 4 && arr.isAppOfArity ``List.toArray 2 do
    throwError "transfer_keeps: arguments it does not know:{indentExpr args}"
  let n := args.getArg! 1
  let mut rvs := #[]
  for (r, _) in cells do
    let some rv := natLit? (← whnfD (mkApp2 (mkConst ``Fin.val) (mkConst ``Reg.count) r))
      | throwError "transfer_keeps: not a register number:{indentExpr r}"
    rvs := rvs.push rv
  let es := (← listCells (arr.getArg! 1) (rvs.foldl max 0 + 1)).map (·.1)
  -- from the last kept register back
  let mut pf := mkConst ``True.intro
  for ((r, cell), rv) in cells.reverse.zip rvs.reverse do
    let some e := es[rv]? | throwError "transfer_keeps: register {rv} is past the arguments"
    unless e.isAppOfArity ``GetElem.getElem 8 && e.getArg! 5 == v &&
        natLit? (e.getArg! 6) == some rv do
      throwError "transfer_keeps: register {rv} is not kept:{indentExpr e}"
    let hty := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat)
      (mkApp2 (mkConst ``Fin.val) (mkConst ``Reg.count) r) n
    let eq := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Value) e
    pf := mkAppN (mkConst ``KeepsAll.cons)
      #[n, v, args, r, cell.getArg! 2, .lam `h hty eq .default, pf]
  return mkAppN (mkConst ``KeepsAll.keepsArgs) #[n, v, args, ks, pf]

/-- A proof of `TransferKeeps ks v t` for a step equation's right side `t`, as
`Widths.transferProof` splits it. -/
partial def transferProof (ks : Expr) (cells : Array (Expr × Expr)) (v t : Expr) :
    MetaM Expr := do
  let t := zetaHead t
  if t.isAppOfArity ``ite 5 then
    let σ := (t.getArg! 0).getArg! 1
    return mkAppN (mkConst ``transferKeeps_ite)
      #[σ, ks, v, t.getArg! 1, t.getArg! 2, t.getArg! 3, t.getArg! 4,
        ← transferProof ks cells v (t.getArg! 3), ← transferProof ks cells v (t.getArg! 4)]
  if t.isAppOfArity ``dite 5 then
    let σ := (t.getArg! 0).getArg! 1
    let c := t.getArg! 1
    let a := t.getArg! 3
    let b := t.getArg! 4
    let pa ← withLocalDeclD `h c fun h => do
      mkLambdaFVars #[h] (← transferProof ks cells v (a.beta #[h]))
    let pb ← withLocalDeclD `h (mkNot c) fun h => do
      mkLambdaFVars #[h] (← transferProof ks cells v (b.beta #[h]))
    return mkAppN (mkConst ``transferKeeps_dite) #[σ, ks, v, c, t.getArg! 2, a, b, pa, pb]
  if t.isAppOfArity ``Transfer.stuck 5 then return mkConst ``True.intro
  if t.isAppOfArity ``Transfer.jump 6 || t.isAppOfArity ``Transfer.call 7 then
    let loc ← whnfR (t.getArg! 5)
    if loc.isAppOfArity ``Location.mk 7 then return ← argsProof ks cells v (loc.getArg! 5)
  if t.isAppOfArity ``Transfer.returned 6 then
    let o ← whnfR (t.getArg! 5)
    if o.isAppOfArity ``Output.mk 6 then return ← argsProof ks cells v (o.getArg! 3)
  let t' ← whnfR t
  if t' != t then return ← transferProof ks cells v t'
  throwError "transfer_keeps: a transfer it does not know:{indentExpr t}"

/-- `transfer_keeps` closes `TransferKeeps ks v t`, `t` a step equation's right side (after
`rw [b<k>_eval]`) and `ks` a list literal (or a definition of one, `keeps_b<k>`): each condition
split, at each jump, call or return each register of `ks` the block's own argument `v[r]`, by
`rfl`. Like `transfer_widths`, it builds the proof directly. -/
elab "transfer_keeps" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let_expr TransferKeeps _ ks v t := ty
    | throwError "transfer_keeps: the goal is not `TransferKeeps _ _ _`:{indentExpr ty}"
  goal.assign (← transferProof ks (← listCells ks) v t)
  replaceMainGoal []

end Keeps


/-- Entering a block with `AbiShape` is an entry that keeps it. -/
theorem widthOutcome_enter (img : Image σ) (f : Sym) (b : Nat)
    (args : Values Value Reg.count) (m : σ) (stack : List (Frame σ))
    (h : AbiShape args) :
    WidthOutcome img (.ofOption (Thread.enter img f b args m stack)) := by
  generalize he : Thread.enter img f b args m stack = t
  cases t with
  | none => trivial
  | some t => exact ⟨f, b, args, m, stack, he, h⟩

/-- Entering a function by name with `AbiShape` keeps it. -/
theorem widthOutcome_enterFn (img : Image σ) (f : Sym)
    (args : Values Value Reg.count) (m : σ) (stack : List (Frame σ))
    (h : AbiShape args) :
    WidthOutcome img (.ofOption (Thread.enterFn img f args m stack)) := by
  unfold Thread.enterFn
  split
  · trivial
  · exact widthOutcome_enter img f _ args m stack h

/-- Entering a function by address with `AbiShape` keeps it. -/
theorem widthOutcome_enterAt (img : Image σ) (a : BitVec 64)
    (args : Values Value Reg.count) (m : σ) (stack : List (Frame σ))
    (h : AbiShape args) :
    WidthOutcome img (.ofOption (Thread.enterAt img a args m stack)) := by
  unfold Thread.enterAt
  split
  · trivial
  · exact widthOutcome_enterFn img _ args m stack h

/-- Returning values with `AbiShape`, to the caller's continuation, a signal restorer or the
thread's end, keeps it. -/
theorem widthOutcome_ret (img : Image σ) (stack : List (Frame σ))
    (o : Output Value σ Reg.count) (h : AbiShape o.values) :
    WidthOutcome img (Thread.ret img stack o) := by
  cases stack with
  | nil => exact h
  | cons fr rest =>
    cases fr with
    | call f k guard =>
      simp only [Thread.ret]
      split
      · exact widthOutcome_enter img f k o.values o.store rest h
      · trivial
    | restorer =>
      simp only [Thread.ret]
      split
      · exact widthOutcome_enterAt img _ o.values o.store rest h
      · trivial
    | signal r => trivial

/-- A transfer that keeps the shape gives a step outcome that keeps it, for every kind of target: a
local block, a function by name or through a pointer, and the kernel's. -/
theorem widthOutcome_transfer (img : Image σ) (f : Sym) (b : Nat)
    (stack : List (Frame σ)) (tr : Transfer Value σ Target Target.sig Reg.count)
    (h : TransferWidths tr) : WidthOutcome img (Thread.transfer img f b stack tr) := by
  cases tr with
  | stuck => trivial
  | returned o => exact widthOutcome_ret img stack o h
  | jump loc =>
    obtain ⟨target, args, m⟩ := loc
    cases target with
    | «local» k => exact widthOutcome_enter img f k args m stack h
    | fn g => exact widthOutcome_enterFn img g args m stack h
    | dyn => exact widthOutcome_enterAt img _ _ m stack (abiShape_dynArgs h)
    | sys => trivial
    | trap => trivial
    | sigreturn =>
      simp only [Thread.transfer]
      split <;> trivial
  | call loc fr =>
    obtain ⟨target, args, m⟩ := loc
    obtain ⟨cont, kept, arity, guard⟩ := fr
    cases cont <;> try { cases target <;> trivial }
    rename_i k
    cases target with
    | «local» k' => exact widthOutcome_enter img f k' args m (.call f k guard :: stack) h
    | fn g => exact widthOutcome_enterFn img g args m (.call f k guard :: stack) h
    | dyn => exact widthOutcome_enterAt img _ _ m (.call f k guard :: stack) (abiShape_dynArgs h)
    | sys => trivial
    | trap => trivial
    | sigreturn => trivial

/-! ### A function's blocks, a step at a time -/

/-- Every block of `F` from block `k` on satisfies `P`: a function's blocks a step at a time
(`cons`: block `k`'s body, which the kernel finds; `nil`: no block from `k` on), so that no proof
splits on the blocks. -/
def Func.BlocksFrom (F : Func σ) (P : Body σ → Prop) (k : Nat) : Prop :=
  ∀ b body, k ≤ b → F.blocks b = some body → P body

/-- No block from `k` on. -/
theorem Func.BlocksFrom.nil {F : Func σ} {P : Body σ → Prop} {k : Nat}
    (h : ∀ b, k ≤ b → F.blocks b = none) : F.BlocksFrom P k := by
  intro b body hk hb
  rw [h b hk] at hb
  cases hb

/-- A label with no body needs no width witness. -/
theorem Func.BlocksFrom.skip {F : Func σ} {P : Body σ → Prop} {k : Nat}
    (absent : F.blocks k = none) (next : F.BlocksFrom P (k + 1)) : F.BlocksFrom P k := by
  intro b body le found
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · rw [absent] at found; cases found
  · exact next b body lt found

/-- Block `k` is `body`, which satisfies `P`, and so do the blocks after it. -/
theorem Func.BlocksFrom.cons {F : Func σ} {P : Body σ → Prop} {k : Nat} {body : Body σ}
    (hk : F.blocks k = some body) (h : P body) (next : F.BlocksFrom P (k + 1)) :
    F.BlocksFrom P k := by
  intro b body' hle hb
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · rw [hk] at hb
    cases hb
    exact h
  · exact next b body' hlt hb

/-- Every block of `F` satisfies `P`. -/
theorem Func.BlocksFrom.all {F : Func σ} {P : Body σ → Prop} (h : F.BlocksFrom P 0) {b : Nat}
    {body : Body σ} (hb : F.blocks b = some body) : P body :=
  h b body (Nat.zero_le b) hb

variable [PhysicalMemory σ] [WriteGuard σ]

/-- Every block of every function of `img`, run from arguments with `AbiShape` in any memory,
transfers with `AbiShape`. A consumer proves it per image, a block at a time. -/
def Image.PreservesAbiShape (img : Image σ) : Prop :=
  ∀ f F b body args m, img.func f = some F → F.blocks b = some body →
    AbiShape args → TransferWidths (body.eval (dialect img.code) args m)

/-! ### A function's and an image's certificates, a block at a time -/

/-- Block `body`, run in code map `code` and memory `mem` from arguments with `AbiShape`, transfers
with it (a block's `b<k>_widths`, which `tools/lift --widths` writes). -/
def BlockWidths (code : CodeMap) (mem : σ) (body : Body σ) : Prop :=
  ∀ v, AbiShape v → TransferWidths (body.eval (dialect code) v mem)

/-- Every block of entry `e`'s function, at its placement, in code map `code`, keeps the shape (a
function's `blocks_widths`). -/
def Entry.PreservesAbiShape (code : CodeMap) (e : Entry σ) : Prop :=
  ∀ b body args m, e.func.blocks b = some body → AbiShape args →
    TransferWidths (body.eval (dialect code) args m)

/-- The image of a list of entries keeps the shape if each entry does: a generated image's
`image_preservesAbiShape`, an entry at a time. -/
theorem Image.ofList.preservesAbiShape {entries : List (Entry σ)} {code : CodeMap}
    (h : ∀ e ∈ entries, e.PreservesAbiShape code) :
    (Image.ofList entries code).PreservesAbiShape := by
  intro f F b body args m hf hb hw
  obtain ⟨e, he, rfl⟩ := Image.func_eq_some hf
  exact h e (Image.ofList_entry_eq_some he).1 b body args m hb hw

/-- In an image that preserves the shape, a block step from an entry that keeps it keeps it. -/
theorem widthOutcome_blockStep {img : Image σ} (himg : img.PreservesAbiShape)
    {t : Thread σ} (ht : WidthEntry img t) : WidthOutcome img (t.blockStep img) := by
  obtain ⟨f, b, args, m, stack, he, hw⟩ := ht
  obtain ⟨F, body, hf, hb, rfl⟩ := Thread.enter_eq_some he
  simp only [Thread.blockStep, hf]
  exact widthOutcome_transfer img f b stack _ (himg f F b body args m hf hb hw)

/-- In an image that preserves the shape, an execution entered with `AbiShape` returns with it. -/
theorem Thread.Exec.abiShape {img : Image σ} (himg : img.PreservesAbiShape)
    {t : Thread σ} {o : Output Value σ Reg.count} (h : Thread.Exec img t o)
    (ht : WidthEntry img t) : AbiShape o.values := by
  induction h with
  | done hs => simpa only [hs, WidthOutcome] using widthOutcome_blockStep himg ht
  | next hs _ ih =>
    apply ih
    simpa only [hs, WidthOutcome] using widthOutcome_blockStep himg ht

/-- Contract `S`, asking `AbiShape` of the arguments at the entry and giving it of the returned
values. -/
def FnSpec.withAbiShape (S : FnSpec σ) : FnSpec σ where
  Ctx := S.Ctx
  pre c args m := S.pre c args m ∧ AbiShape args
  post c o := S.post c o ∧ AbiShape o.values

/-- A function that satisfies `S` in an image that preserves the shape satisfies `S.withAbiShape`:
its contract's execution keeps it. A caller then meets a later callee's entry atoms for the
registers this callee clobbered. -/
theorem Satisfies.withAbiShape {img : Image σ} {f : Sym} {S : FnSpec σ}
    (h : Satisfies img f S) (himg : img.PreservesAbiShape) :
    Satisfies img f S.withAbiShape := by
  intro c args m hp
  obtain ⟨t, o, he, hx, ho⟩ := h c args m hp.1
  refine ⟨t, o, he, hx, ho, hx.abiShape himg ?_⟩
  obtain ⟨F, body, hf, hb, rfl⟩ := Thread.enterFn_eq_some he
  exact ⟨f, F.entry, args, m, [], Thread.enter_of_blocks hf hb args m [], hp.2⟩

omit [WriteGuard σ] in
/-- A machine state's registers, as the VM reads them, have `AbiShape`. -/
theorem abiShape_regsOf (s : X86.State σ) : AbiShape (regsOf s) := by
  refine ⟨fun i hi hn => ?_, fun hn => ?_, fun hn => ?_, fun hn => ?_, fun hn => ?_⟩
  · rw [regsOf_get]
    simp only [Reg.ofIndex, hi, ite_true, Reg.read]
  all_goals
    rw [regsOf_get]
    try rfl

/-! ### A frame contract's core with the shape -/

/-- A frame contract's core, asking `AbiShape` of the arguments at the entry and giving it of the
returned values: the core of a frame contract under `FnSpec.withAbiShape`
(`Satisfies.framed_of_withAbiShape`), and the form a registered frame contract states
(`<F>_satisfies_framed`). -/
def FnCore.withAbiShape (core : FnCore) : FnCore where
  Ctx := core.Ctx
  pre c fr args m := core.pre c fr args m ∧ AbiShape args
  post c fr o := core.post c fr o ∧ AbiShape o.values
  footprint := core.footprint

/-- A frame contract under `FnSpec.withAbiShape` (`Satisfies.withAbiShape`) is the frame contract of
the core with the shape (`FnCore.withAbiShape`), the form `x86_call` takes. -/
theorem Satisfies.framed_of_withAbiShape {img : Image Ram} {g : Sym} {mg : FrameInfo}
    {core : FnCore} (h : Satisfies img g (mg.withFrame img.code core).withAbiShape) :
    Satisfies img g (mg.withFrame img.code core.withAbiShape) :=
  h.mono id (fun _ _ _ ⟨ho, hf, hc, hw⟩ => ⟨⟨ho, hf, hc⟩, hw⟩)
    fun _ _ ⟨⟨ht, hf, hw, hc⟩, hwo⟩ => ⟨ht, hf, hw, hc, hwo⟩

/-- The shape of a return of a frame contract with the shape. -/
theorem FrameInfo.Returned.abiShape {m : FrameInfo} {code : CodeMap} {core : FnCore}
    {fr : Activation} {c : core.Ctx} {o : Output Value Ram Reg.count}
    (h : m.Returned code core.withAbiShape fr c o) : AbiShape o.values :=
  h.core.2

end X86Proofs.VM
