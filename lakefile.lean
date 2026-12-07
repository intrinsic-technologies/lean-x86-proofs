import Lake
open Lake DSL

package x86proofs

require x86 from git
  "https://github.com/intrinsic-technologies/lean-x86" @ "3f0a58e4d157fb94abdcda73b0acdf35d4295d87"

@[default_target]
lean_lib X86Proofs where
  globs := #[.andSubmodules `X86Proofs]

lean_exe «lift-registry» where
  root := `X86Proofs.VM.LiftRegistry
