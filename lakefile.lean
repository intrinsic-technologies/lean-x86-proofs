import Lake
open Lake DSL

package x86proofs

require x86 from git
  "https://github.com/intrinsic-technologies/lean-x86" @ "a207dd6ad1b02d2e9413c3ce9649ced00c7d8d15"

@[default_target]
lean_lib X86Proofs where
  globs := #[.andSubmodules `X86Proofs]

lean_exe «lift-registry» where
  root := `X86Proofs.VM.LiftRegistry
