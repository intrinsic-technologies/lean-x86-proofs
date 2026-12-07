import Lean

/-!
# Simp set and tag for evaluating blocks

Registered here because an attribute cannot be used in the file that registers it.

- `cfg_eval`: what `cfg_eval` (`CFG/Eval.lean`) rewrites with to run a block of a literal program:
  the semantics (`Program.step`, `Block.eval`, `Terminator.eval`, `Transfer.next`, edges, frames,
  pure dialects), the simprocs that look a label's block up, run a block and read literal value
  vectors, and what a dialect adds (the lifted IR's, `Lift/Eval.lean`, and its effects' value
  lemmas).
- `cfg_block`: the definitions `cfg_eval` unfolds to look a label's block up and run it, which
  `simp` itself never unfolds: a generated block definition of at most `--step-limit`
  instructions (`b_<label>`, its chunks) and a group's blocks (`Label.G<k>.block`). A tag, not a
  simp attribute, so marking a definition costs no equation lemmas.
-/

register_simp_attr cfg_eval

namespace X86Proofs.CFG

/-- `@[cfg_block]`: a definition `cfg_eval` unfolds to look a label's block up and run it. -/
initialize cfgBlockAttr : Lean.TagAttribute ←
  Lean.registerTagAttribute `cfg_block "a definition cfg_eval unfolds to look up and run a block"

end X86Proofs.CFG
