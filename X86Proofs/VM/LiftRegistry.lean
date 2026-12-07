import X86Proofs.VM.RegistryExt

/-!
# `lake exe lift-registry <Lib> [OUT]`

Writes the registry of the library whose root module is `Lib`: it
imports `Lib`, built beforehand
(`lake build Lib`), and writes, as JSON, every `@[vm_fn]` function its modules declare with its
code, signature, step equations, frame and `@[vm_spec]` contracts (`Registry.json`,
`VM/RegistryExt.lean`), to `OUT`, else to the standard output. It depends on nothing of the VM: the
records are read from the imported environment.
-/

open Lean X86Proofs.VM.Registry

/-- Write the registry of the library `args[0]` to `args[1]` or the standard output. -/
def main (args : List String) : IO UInt32 := do
  let some (lib, out?) := (match args with
      | [lib] => some (lib, none)
      | [lib, out] => some (lib, some out)
      | _ => none : Option (String × Option String))
    | do IO.eprintln "usage: lake exe lift-registry <Lib> [OUT]"; return 1
  initSearchPath (← findSysroot)
  let lib := lib.toName
  let env ← importModules #[{ module := lib }] {} (trustLevel := 1024)
  let text := (json env lib).pretty ++ "\n"
  match out? with
  | some out => IO.FS.writeFile out text
  | none => IO.print text
  return 0
