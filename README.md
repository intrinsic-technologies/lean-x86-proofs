# lean-x86-proofs

Lemmas about [lean-x86](https://github.com/intrinsic-technologies/lean-x86). For each instruction
form it covers, the library proves what one `step` of lean-x86's machine does and states the result
as a Hoare triple with a single effect.

At the level of single instructions, the library covers decoding, single steps, per-instruction
triples, and the rules that compose triples over straight-line code.

Above that level, it lifts a binary's functions to a control-flow-graph IR run by a VM. lean-x86's
bare machine is proved to refine the VM, so contracts proved against the VM hold on the machine.

## Build

Build with the Lean toolchain named in `lean-toolchain`:

```sh
lake build
```

## Layout

| Path | Contents |
|---|---|
| `X86Proofs/Core/` | Facts about lean-x86's state and helpers that involve no stepping: its spec monads and the `spec_run` tactic, registers, flags, operands, the oracle, and the SSE and x87 value models |
| `X86Proofs/Step/` | lean-x86's `step`, taken apart: fetch, prefixes, decoding (one file per opcode byte, in `Step/Decode/`), addresses, paging and memory, and `ReadyToStep`, the machine facts every step lemma assumes |
| `X86Proofs/Program/` | Hoare triples over `step`; effects, which give every instruction the same postcondition shape; composing effects over a block; runs of lean-x86's return-boundary runner; and the write-back facts the instruction folders share (`Program/ReadWrite/`) |
| `X86Proofs/Instructions/` | One folder per instruction, holding its operation and, for each form, a decode, form, step and triple theorem |
| `X86Proofs/CFG/` | The CFG IR with calls and returns, programs as levels and their simulations block by block, and the machine as a level |
| `X86Proofs/Lift/` | The lifted IR, which writes x86 code as CFG blocks over the machine's registers; its lockstep rules against the machine; and the per-effect footprints and value lemmas under `Generated/` |
| `X86Proofs/VM/` | Lifted functions by name, images, threads and their executions; the machine's simulation of the VM; function contracts and frames; the registry; and refinement per function (`VM/Refine/`) |
| `X86Proofs/Refine/` | What refinement's steps share: atoms of a lifted location, memory facts, and the normal form of the `x86_refine` tactic |
| `X86Proofs/UserProofs/` | Functions lifted once and frozen (`memcpy`, `memset`, `copy16`, `zero16`, `put_record` and `sha256Digest`), with the contracts proved about them. `X86Proofs.lean` does not import them |
| `X86Proofs.lean` | The library root |
