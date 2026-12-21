import Lean

/-!
# The registry's records

A proof library ships lifted functions and the contracts it proves of them
. The attributes
`@[vm_fn]` and `@[vm_spec]` (`VM/Registry.lean`) record them in the environment as the records
here, and `lake exe lift-registry <Lib>` (`VM/LiftRegistry.lean`) writes them as the library's
registry, a JSON file.

This module depends on nothing of the VM, so that the executable does not compile the library: it
imports the library's root module and reads these records from the environment.

- `FnRecord`: a `@[vm_fn]` declaration of a `LiftedFn`: the declaration and its module, the
  function's symbol, its memory model, the lifter's version, its signature's masks and its code
  (`CodeRecord`: the bytes with every relocation's field zero, the instructions, the blocks, the
  relocations with their fields' sizes, the links).
- `SpecRecord`: a `@[vm_spec "f"]` contract: the theorem, the function, `Satisfies` or
  `SatisfiesK`, the spec (and the kernel relation) printed with full names, and the theorem's
  binders by kind (`HypRecord`: the image, the placement, the function's entry, its placement in
  the code, its fragment linked (`linked`) and holding (`env`, also a ranked step's below its
  rank), a ranked step's rank (`rank`), a callee's contract (`callee`), anything else).
- `EnvRecord`: a `@[vm_env "f"]` fragment (`VM/Env.lean`, `VM/EnvAttr.lean`): the declaration,
  the function, whether it is the function's frozen one (of its code) or a theorem's, its callees
  (`CalleeRecord`: symbol, signature, the registered contract assumed, whether it is ranked), slots
  and constants. A `linked` or `env` binder's record carries its fragment's.
- `fnExt`, `specExt`, `envExt`: the environment extensions holding them; `Registry.json`: the
  registry of the records an environment has, with the step equations, the frame and the lockstep
  at every placement each function's module declares.
-/

namespace X86Proofs.VM.Registry

open Lean

/-- A relocation of a function's code: its field's offset and size, its kind (`pc32`, `plt32`,
`abs32`, `abs32s`, `abs64`), its symbol and addend. -/
structure RelocRecord where
  offset : Nat
  size : Nat
  kind : String
  sym : String
  addend : Int
  deriving Inhabited, Repr

/-- A function's code: its bytes with every relocation's field zero, its instructions (offset,
length), its blocks (first instruction), its relocations, and the functions it runs into at its
end (offset, symbol). -/
structure CodeRecord where
  bytes : List Nat
  instrs : List (Nat × Nat)
  blocks : List Nat
  relocs : List RelocRecord
  links : List (Nat × String)
  deriving Inhabited, Repr

/-- A `@[vm_fn]` declaration: the `LiftedFn`, its module, its symbol, its memory model, the
lifter's version, its signature's masks, and its code. -/
structure FnRecord where
  decl : Name
  module : Name
  name : String
  memory : String
  lifter : Option String
  args : Nat
  ret : Nat
  code : CodeRecord
  deriving Inhabited, Repr

/-- A callee of a fragment: its symbol, its signature's masks, the registered contract
(`@[vm_spec]`) it is assumed to satisfy, if any, and whether it is ranked (`Callee.ranked`: on the
function's own recursion, assumed only below the current rank by a ranked step). -/
structure CalleeRecord where
  name : String
  args : Nat
  ret : Nat
  source : Option Name := none
  ranked : Bool := false
  /-- The callee supplies a contract through the kernel for a HoldsCalls binder. -/
  calls : Bool := false
  deriving Inhabited, Repr, BEq

/-- A `@[vm_env "f"]` fragment: its declaration, the function, whether it is the function's
frozen fragment (of its code: `@[vm_env "f" frozen]`) or a theorem's, its callees, its slots
(symbol, target) and its constants (symbol, bytes). -/
structure EnvRecord where
  decl : Name
  fn : String
  frozen : Bool
  callees : List CalleeRecord
  slots : List (String × String)
  constants : List (String × List Nat)
  callsDeployment : Bool := false
  deriving Inhabited, Repr

/-- A binder of a contract theorem: its kind (`image`, `placement`, `entry`, `placed`, `linked`,
`env`, `envCalls`, `rank`, `callee`, `other`, or `implicit`), whether it is explicit, the function it is about,
a callee's contract (`Satisfies` or `SatisfiesK`) and spec, the type of a `rank` binder or any
other, and a `linked` or `env` binder's fragment. -/
structure HypRecord where
  kind : String
  explicit : Bool
  fn : Option String := none
  contract : Option String := none
  spec : Option String := none
  type : Option String := none
  env : Option EnvRecord := none
  /-- The heads of a foreign entry's lift, from its outermost alias inward. -/
  entryDecls : List Name := []
  deriving Inhabited, Repr

/-- A `@[vm_spec]` contract: the theorem, the function, `Satisfies` or `SatisfiesK`, the spec and
the kernel relation printed with full names, and the theorem's binders. -/
structure SpecRecord where
  thm : Name
  fn : String
  contract : String
  spec : String
  kernel : Option String
  hyps : Array HypRecord
  ownEntries : List (List Name)
  deriving Inhabited, Repr

/-- The `@[vm_fn]` records of an environment. -/
initialize fnExt : SimplePersistentEnvExtension FnRecord (Array FnRecord) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/-- The `@[vm_spec]` records of an environment. -/
initialize specExt : SimplePersistentEnvExtension SpecRecord (Array SpecRecord) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/-- The `@[vm_env]` records of an environment. -/
initialize envExt : SimplePersistentEnvExtension EnvRecord (Array EnvRecord) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/-- Every record of an extension, from the modules an environment imports (without running the
extension's import function, so that it reads an environment imported without loading
extensions) and from the environment's own. -/
def allEntries {α : Type} [Inhabited α] (ext : SimplePersistentEnvExtension α (Array α))
    (env : Environment) : Array α := Id.run do
  let mut out := #[]
  for i in [0:env.header.moduleNames.size] do
    out := out ++ ext.getModuleEntries env i
  return out ++ ext.getEntries env

/-- A number as a hexadecimal string, `0x…`. -/
def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- Bytes as a string of hexadecimal pairs. -/
def hexBytes (bytes : List Nat) : String :=
  String.join (bytes.map fun b =>
    let s := String.ofList (Nat.toDigits 16 b)
    if s.length < 2 then "0" ++ s else s)

/-- An optional string as JSON. -/
def optJson : Option String → Json
  | some s => Json.str s
  | none => Json.null

/-- A relocation as JSON. -/
def RelocRecord.json (r : RelocRecord) : Json :=
  Json.mkObj [("offset", r.offset), ("size", r.size), ("kind", r.kind), ("sym", r.sym),
    ("addend", r.addend)]

/-- A function's code as JSON. -/
def CodeRecord.json (c : CodeRecord) : Json :=
  Json.mkObj [("bytes", hexBytes c.bytes),
    ("instrs", Json.arr (c.instrs.toArray.map fun (o, l) => Json.arr #[o, l])),
    ("blocks", Json.arr (c.blocks.toArray.map fun b => toJson b)),
    ("relocs", Json.arr (c.relocs.toArray.map RelocRecord.json)),
    ("links", Json.arr (c.links.toArray.map fun (o, s) => Json.arr #[o, Json.str s]))]

/-- A fragment's callee as JSON: its symbol, its signature, its source (`null`: none), and
`"ranked": true` for a ranked call and `"calls": true` for a contract through the kernel. -/
def CalleeRecord.json (c : CalleeRecord) : Json :=
  Json.mkObj ([("name", Json.str c.name),
    ("sig", Json.mkObj [("args", Json.str (hex c.args)), ("ret", Json.str (hex c.ret))]),
    ("source", optJson (c.source.map Name.toString))] ++
    (if c.ranked then [("ranked", Json.bool true)] else []) ++
    (if c.calls then [("calls", Json.bool true)] else []))

/-- A fragment as JSON: its declaration, its callees, slots and constants. -/
def EnvRecord.json (e : EnvRecord) : Json :=
  Json.mkObj ([("decl", Json.str e.decl.toString),
    ("callees", Json.arr (e.callees.toArray.map CalleeRecord.json)),
    ("slots", Json.arr (e.slots.toArray.map fun (s, t) =>
      Json.mkObj [("sym", Json.str s), ("target", Json.str t)])),
    ("constants", Json.arr (e.constants.toArray.map fun (s, b) =>
      Json.mkObj [("sym", Json.str s), ("bytes", Json.str (hexBytes b))]))] ++
    (if e.callsDeployment then [("callsDeployment", Json.bool true)] else []))

/-- The first registered declaration along an entry's alias chain. An unregistered foreign
entry keeps its syntactic head so that the missing lift can be diagnosed. -/
def entryDecl? (names : List Name) (isLift : Name → Bool) : Option Name :=
  names.find? isLift <|> names.head?

/-- A binder of a contract as JSON. -/
def HypRecord.json (h : HypRecord) (isLift : Name → Bool := fun _ => false) : Json :=
  Json.mkObj ([("kind", Json.str h.kind), ("explicit", Json.bool h.explicit)] ++
    (h.fn.map fun s => [("fn", Json.str s)]).getD [] ++
    ((entryDecl? h.entryDecls isLift).map fun n => [("entryDecl", Json.str n.toString)]).getD [] ++
    (h.contract.map fun s => [("contract", Json.str s)]).getD [] ++
    (h.spec.map fun s => [("spec", Json.str s)]).getD [] ++
    (h.type.map fun s => [("type", Json.str s)]).getD [] ++
    (h.env.map fun e => [("env", e.json)]).getD [])

/-- A contract as JSON. -/
def SpecRecord.json (s : SpecRecord) (isLift : Name → Bool := fun _ => false) : Json :=
  Json.mkObj [("theorem", Json.str s.thm.toString), ("contract", Json.str s.contract),
    ("spec", Json.str s.spec), ("kernel", optJson s.kernel),
    ("hyps", Json.arr (s.hyps.map (·.json isLift)))]

/-- A function's record as JSON, with its step equations, its frame and its lockstep at every
placement as the environment declares them beside its `LiftedFn` (`b<k>_eval`, `frameInfo`,
`funcInstrs`: `instrs` only when it has one), and its contracts. -/
def FnRecord.json (env : Environment) (specs : Array SpecRecord) (f : FnRecord)
    (uniqueSymbol := true) (isLift : Name → Bool := fun _ => false) : Json :=
  let matching := specs.filter fun s =>
    (s.fn == f.name &&
      (if s.ownEntries.isEmpty then uniqueSymbol
       else s.ownEntries.all fun names => entryDecl? names isLift == some f.decl)) ||
    (s.fn != f.name && !s.ownEntries.isEmpty &&
      s.ownEntries.all fun names => entryDecl? names isLift == some f.decl)
  let ns := f.decl.getPrefix
  let evals := (List.range f.code.blocks.length).filterMap fun k =>
    let n := ns ++ Name.mkSimple s!"b{k}_eval"
    if env.contains n then some (Json.str n.toString) else none
  let frame := ns ++ `frameInfo
  let instrs := ns ++ `funcInstrs
  let expiry := ns ++ `blocks_expiry
  Json.mkObj ([("name", Json.str f.name), ("fn", Json.str f.decl.toString),
    ("module", Json.str f.module.toString), ("memory", Json.str f.memory),
    ("lifter", optJson f.lifter),
    ("sig", Json.mkObj [("args", Json.str (hex f.args)), ("ret", Json.str (hex f.ret))]),
    ("code", f.code.json), ("eval", Json.arr evals.toArray),
    ("frame", if env.contains frame then Json.str frame.toString else Json.null)] ++
    (if env.contains instrs then [("instrs", Json.str instrs.toString)] else []) ++
    (if env.contains expiry then [("expiry", Json.str expiry.toString)] else []) ++
    [("specs", Json.arr (matching.map (·.json isLift)))])

/-- The registry of the library `lib`, from an environment that imports it: every `@[vm_fn]`
function with its contracts (`@[vm_spec]`), in the order they were declared. -/
def json (env : Environment) (lib : Name) (ownedOnly := false) : Json :=
  let fns := allEntries fnExt env
  let owned := fns.filter fun f => !ownedOnly || lib.isPrefixOf f.module
  let specs := allEntries specExt env
  let registered := NameSet.ofArray (fns.map (·.decl))
  Json.mkObj [("format", (1 : Nat)), ("library", Json.str lib.toString),
    ("functions", Json.arr (owned.map fun f =>
      let unique := !fns.any fun other => other.name == f.name && other.decl != f.decl
      f.json env specs unique registered.contains))]

end X86Proofs.VM.Registry
