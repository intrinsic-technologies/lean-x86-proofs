import X86Proofs.UserProofs.Copy16.Lifted
import X86Proofs.UserProofs.Memcpy
import X86Proofs.VM.CallSite
import X86Proofs.VM.EnvAttr
import X86Proofs.VM.Registry

/-!
# `copy16`'s contracts

`copy16` is `mov edx, 16; jmp memcpy`: a stub that copies 16 bytes through `memcpy`, by a tail
call through a `plt32` relocation (from a small test program). `Lifted/` is its frozen lift,
with its fragment of its code (`Lifted.Fn.copy16.env`, `@[vm_env "copy16" frozen]`: it calls
`memcpy`), and its certificate at every placement takes that fragment's hypotheses.

Its contracts assume `memcpy`'s through fragments of that shape (`@[vm_env "copy16"]`), each callee
naming the registered contract it assumes (`source`). At a binary, `M.Specs` passes that
contract's instance where it has one, and leaves a hypothesis about `memcpy` where it has none
(`VM/EnvAt.lean`). The contracts:

- `copy16_satisfies` (`copy16Spec`: `memcpy`'s flat contract for 16 bytes), from
  `memcpy_satisfies` (`copy16Env`): its block's step equation and `Satisfies.tail_exec`;
- `copy16_satisfies_framed` (its frozen frame around `copy16Core`, with the ABI's shape,
  `FnCore.withAbiShape`), from `memcpy_satisfies_framed` (`copy16FramedEnv`):
  `Satisfies.of_tail_stub`, the registers the jump keeps by `rfl` on the step equation, the jump's
  registers' shape from the entry's (`abi_shape`).

Both are stated on the frozen lift's names, with fragments in place of a binder about the
callee.
-/

namespace X86Proofs.UserProofs.Copy16

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open X86Proofs.UserProofs.Memcpy (MemcpyOk memcpySpec memcpyCore)

/-- `copy16`'s contract in a program of code `code`: `memcpy`'s for 16 bytes, whatever RDX is at
entry. -/
def copy16Spec (code : CodeMap) : FnSpec Ram where
  Ctx := CFG.Values Value Reg.count × Ram
  pre c args mem := args = c.1 ∧ mem = c.2 ∧ args[22].get 1 = 0 ∧
    MemcpyOk code mem (args[6].get 64) (args[7].get 64) 16 ∧
    RangeApart (args[7].get 64) 16 (args[4].get 64) 8 ∧
    LoadOk mem (args[4].get 64) 8 ∧ (memLoad mem (args[4].get 64) 64).toNat < 2 ^ 32
  post c o := o.values[0] = ⟨64, c.1[7].get 64⟩ ∧ o.values[4] = ⟨64, c.1[4].get 64 + 8⟩ ∧
    o.tag = some ⟨64, memLoad c.2 (c.1[4].get 64) 64⟩ ∧
    o.store = memCopy c.2 (c.1[7].get 64) (c.1[6].get 64) 16

/-- `copy16`'s fragment for `copy16_satisfies`: it jumps to `memcpy` by name, at `memcpy`'s frozen
signature, assuming `memcpy_satisfies`. -/
@[vm_env "copy16"]
def copy16Env : VmEnvironmentFragment Ram where
  callees := [{
    name := "memcpy"
    sig := X86Proofs.UserProofs.Memcpy.Lifted.Fn.memcpy.sig
    spec := fun img _ => memcpySpec img.code
    source := ``X86Proofs.UserProofs.Memcpy.memcpy_satisfies }]

/-- **`copy16`'s contract**, in every image that registers it at any placement, from its fragment
(`copy16Env`): its block sets RDX to 16 and jumps to `memcpy` by name. -/
@[vm_spec "copy16"]
theorem copy16_satisfies (img : Image Ram) (π : Placement)
    (h : img.entry "copy16" = some ⟨Lifted.Fn.copy16.fn, π⟩)
    (_hlinked : copy16Env.Linked π img.code) (henv : copy16Env.Holds img π) :
    Satisfies img "copy16" (copy16Spec img.code) := by
  obtain ⟨hmemcpy, -⟩ : Satisfies img "memcpy" (memcpySpec img.code) ∧ True := henv
  rintro ⟨_, _⟩ args mem ⟨rfl, rfl, hdf, hok, hap, hload, hlow⟩
  have hF : img.func "copy16" = some (Lifted.Fn.copy16.ir π) := Image.func_of_entry h
  obtain ⟨o, hpost, hexec⟩ := hmemcpy.tail_exec
    (t := ⟨"copy16", 0, 0, ⟨args, Lifted.Fn.copy16.b0 π, mem⟩, []⟩) hF
    (Lifted.Fn.copy16.b0_eval img.code mem π args) (c := (_, _)) (by
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
          List.getElem_cons_zero, Value.get_mk]
      · exact hdf
      · exact hok
      · exact hap
      · exact hload
      · exact hlow) rfl
  simp only [memcpySpec, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ,
    List.getElem_cons_zero, Value.get_mk] at hpost
  obtain ⟨h0, h4, -, htag, hmem⟩ := hpost
  exact ⟨_, o, (Thread.enterFn_of_func hF args mem []).trans
    (Thread.enter_of_blocks hF rfl args mem []), hexec, h0, h4, htag, hmem⟩

/-- `copy16`'s core: `memcpy`'s (`memcpyCore`) for 16 bytes, whatever RDX is at entry. -/
def copy16Core (code : CodeMap) : FnCore where
  Ctx := Unit
  pre _ fr _ mem := MemcpyOk code mem fr.rsi fr.rdi 16 ∧ RangeApart fr.rdi 16 fr.rsp 8
  post _ fr o := o.values[0] = ⟨64, fr.rdi⟩ ∧ o.store = memCopy fr.original fr.rdi fr.rsi 16
  footprint _ fr := [⟨fr.rdi.toNat, 16⟩]

/-- `copy16`'s fragment for `copy16_satisfies_framed`: it jumps to `memcpy` by name, assuming
`memcpy_satisfies_framed`. -/
@[vm_env "copy16"]
def copy16FramedEnv : VmEnvironmentFragment Ram where
  callees := [{
    name := "memcpy"
    sig := X86Proofs.UserProofs.Memcpy.Lifted.Fn.memcpy.sig
    spec := fun img _ =>
      X86Proofs.UserProofs.Memcpy.Lifted.Fn.memcpy.frameInfo.withFrame img.code
        (memcpyCore img.code).withAbiShape
    source := ``X86Proofs.UserProofs.Memcpy.memcpy_satisfies_framed }]

/-- **`copy16`'s contract with its frame**, with the ABI's shape, in every image that registers it
at any placement, from its fragment (`copy16FramedEnv`): a stub that sets RDX (`[2]`) and jumps,
the jump's registers' shape from the entry's (`abi_shape`). -/
@[vm_spec "copy16"]
theorem copy16_satisfies_framed (img : Image Ram) (π : Placement)
    (h : img.entry "copy16" = some ⟨Lifted.Fn.copy16.fn, π⟩)
    (_hlinked : copy16FramedEnv.Linked π img.code) (henv : copy16FramedEnv.Holds img π) :
    Satisfies img "copy16"
      (Lifted.Fn.copy16.frameInfo.withFrame img.code (copy16Core img.code).withAbiShape) := by
  obtain ⟨hmemcpy, -⟩ : Satisfies img "memcpy"
      (X86Proofs.UserProofs.Memcpy.Lifted.Fn.memcpy.frameInfo.withFrame img.code
        (memcpyCore img.code).withAbiShape) ∧ True := henv
  exact hmemcpy.of_tail_stub (Image.func_of_entry h) rfl
    (fun args mem => Lifted.Fn.copy16.b0_eval img.code mem π args) [2] (fun _ => ⟨rfl, rfl⟩)
    (by decide)
    fun _ _ _ ⟨hpre, _⟩ => ⟨(), ⟨hpre, by abi_shape⟩,
      fun r hr => ⟨r, hr, Nat.le_refl _, Nat.le_refl _⟩, fun _ ho => ho⟩

end X86Proofs.UserProofs.Copy16
