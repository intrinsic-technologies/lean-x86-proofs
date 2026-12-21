import X86Proofs.UserProofs.Zero16.Lifted
import X86Proofs.UserProofs.Memset
import X86Proofs.VM.CallSite
import X86Proofs.VM.EnvAttr
import X86Proofs.VM.Registry

/-!
# `zero16`'s contracts

`zero16` is `xor esi, esi; mov edx, 16; jmp memset`: a stub that zeroes 16 bytes through
`memset`, by a tail call through a `plt32` relocation (from a small test program).
`Lifted/` is its frozen lift, with its fragment of its code (`Lifted.Fn.zero16.env`,
`@[vm_env "zero16" frozen]`: it calls `memset`), and its certificate at every placement takes that
fragment's hypotheses.

Its contracts assume `memset`'s through fragments of that shape (`@[vm_env "zero16"]`), each callee
naming the registered contract it assumes (`source`). At a binary, `M.Specs` passes that
contract's instance where it has one, and leaves a hypothesis about `memset` where it has none
(`VM/EnvAt.lean`). The contracts:

- `zero16_satisfies` (`zero16Spec`: `memset`'s flat contract for 16 zero bytes), from
  `memset_satisfies` (`zero16Env`): its block's step equation and `Satisfies.tail_exec`;
- `zero16_satisfies_framed` (its frozen frame around `zero16Core`, with the ABI's shape,
  `FnCore.withAbiShape`), from `memset_satisfies_framed` (`zero16FramedEnv`):
  `Satisfies.of_tail_stub`, the registers the jump keeps by `rfl` on the step equation, the jump's
  registers' shape from the entry's (`abi_shape`).

Both are stated on the frozen lift's names, with fragments in place of a binder about the
callee.
-/

namespace X86Proofs.UserProofs.Zero16

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open X86Proofs.UserProofs.Memset (MemsetOk memsetSpec memsetCore)

/-- `zero16`'s contract in a program of code `code`: `memset`'s for 16 zero bytes, whatever RSI
and RDX are at entry. -/
def zero16Spec (code : CodeMap) : FnSpec Ram where
  Ctx := CFG.Values Value Reg.count × Ram
  pre c args mem := args = c.1 ∧ mem = c.2 ∧ args[22].get 1 = 0 ∧
    MemsetOk code mem (args[7].get 64) 16 ∧
    RangeApart (args[7].get 64) 16 (args[4].get 64) 8 ∧
    LoadOk mem (args[4].get 64) 8 ∧ (memLoad mem (args[4].get 64) 64).toNat < 2 ^ 32
  post c o := o.values[0] = ⟨64, c.1[7].get 64⟩ ∧ o.values[4] = ⟨64, c.1[4].get 64 + 8⟩ ∧
    o.tag = some ⟨64, memLoad c.2 (c.1[4].get 64) 64⟩ ∧
    o.store = memFill c.2 (c.1[7].get 64) (0 : BitVec 8) 16

/-- `zero16`'s fragment for `zero16_satisfies`: it jumps to `memset` by name, at `memset`'s frozen
signature, assuming `memset_satisfies`. -/
@[vm_env "zero16"]
def zero16Env : VmEnvironmentFragment Ram where
  callees := [{
    name := "memset"
    sig := X86Proofs.UserProofs.Memset.Lifted.Fn.memset.sig
    spec := fun img _ => memsetSpec img.code
    source := ``X86Proofs.UserProofs.Memset.memset_satisfies }]

/-- **`zero16`'s contract**, in every image that registers it at any placement, from its fragment
(`zero16Env`): its block zeroes RSI, sets RDX to 16 and jumps to `memset` by name. -/
@[vm_spec "zero16"]
theorem zero16_satisfies (img : Image Ram) (π : Placement)
    (h : img.entry "zero16" = some ⟨Lifted.Fn.zero16.fn, π⟩)
    (_hlinked : zero16Env.Linked π img.code) (henv : zero16Env.Holds img π) :
    Satisfies img "zero16" (zero16Spec img.code) := by
  obtain ⟨hmemset, -⟩ : Satisfies img "memset" (memsetSpec img.code) ∧ True := henv
  rintro ⟨_, _⟩ args mem ⟨rfl, rfl, hdf, hok, hap, hload, hlow⟩
  have hF : img.func "zero16" = some (Lifted.Fn.zero16.ir π) := Image.func_of_entry h
  obtain ⟨o, hpost, hexec⟩ := hmemset.tail_exec
    (t := ⟨"zero16", 0, 0, ⟨args, Lifted.Fn.zero16.b0 π, mem⟩, []⟩) hF
    (Lifted.Fn.zero16.b0_eval img.code mem π args) (c := (_, _)) (by
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
          List.getElem_cons_zero, Value.get_mk]
      · exact hdf
      · exact hok
      · exact hap
      · exact hload
      · exact hlow) rfl
  simp only [memsetSpec, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
    List.getElem_cons_zero, Value.get_mk] at hpost
  obtain ⟨h0, h4, -, htag, hmem⟩ := hpost
  exact ⟨_, o, (Thread.enterFn_of_func hF args mem []).trans
    (Thread.enter_of_blocks hF rfl args mem []), hexec, h0, h4, htag, hmem⟩

/-- `zero16`'s core: `memset`'s (`memsetCore`) for 16 zero bytes, whatever RSI and RDX are at
entry. -/
def zero16Core (code : CodeMap) : FnCore where
  Ctx := Unit
  pre _ fr _ mem := MemsetOk code mem fr.rdi 16 ∧ RangeApart fr.rdi 16 fr.rsp 8
  post _ fr o := o.values[0] = ⟨64, fr.rdi⟩ ∧
    o.store = memFill fr.original fr.rdi (0 : BitVec 8) 16
  footprint _ fr := [⟨fr.rdi.toNat, 16⟩]

/-- `zero16`'s fragment for `zero16_satisfies_framed`: it jumps to `memset` by name, assuming
`memset_satisfies_framed`. -/
@[vm_env "zero16"]
def zero16FramedEnv : VmEnvironmentFragment Ram where
  callees := [{
    name := "memset"
    sig := X86Proofs.UserProofs.Memset.Lifted.Fn.memset.sig
    spec := fun img _ =>
      X86Proofs.UserProofs.Memset.Lifted.Fn.memset.frameInfo.withFrame img.code
        (memsetCore img.code).withAbiShape
    source := ``X86Proofs.UserProofs.Memset.memset_satisfies_framed }]

/-- **`zero16`'s contract with its frame**, with the ABI's shape, in every image that registers it
at any placement, from its fragment (`zero16FramedEnv`): a stub that sets RSI and RDX (`[6, 2]`)
and jumps, the jump's registers' shape from the entry's (`abi_shape`). -/
@[vm_spec "zero16"]
theorem zero16_satisfies_framed (img : Image Ram) (π : Placement)
    (h : img.entry "zero16" = some ⟨Lifted.Fn.zero16.fn, π⟩)
    (_hlinked : zero16FramedEnv.Linked π img.code) (henv : zero16FramedEnv.Holds img π) :
    Satisfies img "zero16"
      (Lifted.Fn.zero16.frameInfo.withFrame img.code (zero16Core img.code).withAbiShape) := by
  obtain ⟨hmemset, -⟩ : Satisfies img "memset"
      (X86Proofs.UserProofs.Memset.Lifted.Fn.memset.frameInfo.withFrame img.code
        (memsetCore img.code).withAbiShape) ∧ True := henv
  exact hmemset.of_tail_stub (Image.func_of_entry h) rfl
    (fun args mem => Lifted.Fn.zero16.b0_eval img.code mem π args) [6, 2] (fun _ => ⟨rfl, rfl⟩)
    (by decide)
    fun _ _ _ ⟨hpre, _⟩ => ⟨(), ⟨hpre, by abi_shape⟩,
      fun r hr => ⟨r, hr, Nat.le_refl _, Nat.le_refl _⟩, fun _ ho => ho⟩

end X86Proofs.UserProofs.Zero16
