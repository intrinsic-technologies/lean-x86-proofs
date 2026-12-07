import X86Proofs.UserProofs.Memcpy.Lifted
import X86Proofs.UserProofs.Memory
import X86Proofs.VM.CallSite
import X86Proofs.VM.Present
import X86Proofs.VM.Registry
import X86Proofs.VM.ReadSets
import X86Proofs.VM.Refine.CallChain

/-!
# `memcpy`'s contract

`memcpy(dst, src, n)` as Rust's `compiler_builtins` writes it for x86-64 (47 bytes, no relocation).
It copies the head up to `dst`'s next multiple of
8 with `rep movsb` (at most `n` bytes), the quadwords after it with `rep movsq` and the rest with
`rep movsb`, and returns `dst`: one block, with no branch (the head's length is a `cmovb`).

`Lifted/` is the function's lift, frozen (`tools/userproofs`): its definitions, its step equation
stated in full (`Lifted.Fn.memcpy.b0_eval`) and its certificate at every placement (`funcInstrs`).
A binary whose code has these bytes takes all three when lifted with the user proofs' registry
(`lift.py --registry X86Proofs/UserProofs/registry.json`), and this contract (`memcpy_satisfies`,
in the binary's `M.Specs`).

The contract (`memcpySpec`) is `X86ProofsExamples.VM.CopyLib`'s `copy_bytes`': from DF clear, the
copy allowed (`MemcpyOk`: both ranges below 4 GiB, present and apart, the destination off the page
tables and the code), the destination apart from the return slot, which is readable and holds an
address below 4 GiB, it returns `dst` in RAX, RSP past the return slot, RBX, RBP, R12–R15, DF,
MXCSR and the x87 tag and control words as at entry, tagged with the return address, the memory
with the `n` bytes copied (`memCopy`).

The same contract with `memcpy`'s frame (`memcpy_satisfies_framed`):
its frozen frame (`Lifted.Fn.memcpy.frameInfo`) around a core (`memcpyCore`) of what the code
computes, with the ABI's shape (`FnCore.withAbiShape`:
the registers' widths at its entry and its return, for a caller that calls again after it), proved
once from `memcpy_satisfies` (`Satisfies.withFrame_of_flat`, `VM/CallSite.lean`, then
`Satisfies.withAbiShape_of_returns` on its one block), for a caller that composes calls with frames
(`x86_call`, `Satisfies.callFramed`, `Satisfies.tailFramed`).

What it reads (`memcpy_reads`): its relational contract
(`Satisfies₂`, `VM/ReadSets.lean`) with the read set `memcpyReads`, the `n` bytes at `src` and the
return slot, and the footprint, the `n` bytes at `dst`. Two runs from memories that agree on the
source and the return slot return the same registers and tag and write the same bytes at `dst`.
It is proved from the step equation alone, for any registers (the copies may overlap): each copy
reads its part of the source in both memories alike (`agreeOn_memCopy`), and the three parts join
into the destination (`agreeOn_memCopy_three`). A summary of `memcpy` proved at one memory then
holds at another that differs outside its read set (`Satisfies₂.reuse_frame`).
-/

namespace X86Proofs.UserProofs.Memcpy

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open X86Proofs.UserProofs

/-- What copying `n` bytes from `src` to `dst` asks of the memory `mem` of a program whose code is
`code`: both ranges below 4 GiB, present and apart, the destination off the page tables and the
code. -/
structure MemcpyOk (code : CodeMap) (mem : Ram) (src dst : BitVec 64) (n : Nat) : Prop where
  srcLow : src.toNat + n ≤ 2 ^ 32
  dstLow : dst.toNat + n ≤ 2 ^ 32
  srcMem : ∀ i < n, (mem[src + BitVec.ofNat 64 i]?).isSome
  dstMem : ∀ i < n, (mem[dst + BitVec.ofNat 64 i]?).isSome
  disjoint : src.toNat + n ≤ dst.toNat ∨ dst.toNat + n ≤ src.toNat
  dstTables : PageTableEntriesApart dst.toNat n
  notCode : ∀ x ∈ code, ∀ i < n, x.1 ≠ dst + BitVec.ofNat 64 i

/-- `memcpy`'s contract in a program of code `code` (module docstring). -/
def memcpySpec (code : CodeMap) : FnSpec Ram where
  Ctx := CFG.Values Value Reg.count × Ram
  pre c args mem := args = c.1 ∧ mem = c.2 ∧ args[22].get 1 = 0 ∧
    MemcpyOk code mem (args[6].get 64) (args[7].get 64) (args[2].get 64).toNat ∧
    RangeApart (args[7].get 64) (args[2].get 64).toNat (args[4].get 64) 8 ∧
    LoadOk mem (args[4].get 64) 8 ∧ (memLoad mem (args[4].get 64) 64).toNat < 2 ^ 32
  post c o := o.values[0] = ⟨64, c.1[7].get 64⟩ ∧ o.values[4] = ⟨64, c.1[4].get 64 + 8⟩ ∧
    (∀ i ∈ [3, 5, 12, 13, 14, 15, 22, 39, 50, 51], o.values[i]? = c.1[i]?) ∧
    o.tag = some ⟨64, memLoad c.2 (c.1[4].get 64) 64⟩ ∧
    o.store = memCopy c.2 (c.1[7].get 64) (c.1[6].get 64) (c.1[2].get 64).toNat

/-- The copy allowed in a memory that has every byte `mem` has (`KeepsPresent`: a memory after a
copy, `memCopy_isSome`, or after a run, `Thread.Exec.keeps_present`). -/
theorem MemcpyOk.of_keepsPresent {code : CodeMap} {mem mem' : Ram} {src dst : BitVec 64} {n : Nat}
    (h : MemcpyOk code mem src dst n) (hmem : KeepsPresent mem mem') :
    MemcpyOk code mem' src dst n :=
  { h with srcMem := fun i hi => hmem _ (h.srcMem i hi),
           dstMem := fun i hi => hmem _ (h.dstMem i hi) }

/-- A part of the copy, `size * count` bytes `off` bytes in: the guard of the `rep movs` of `bytes`
at `p` that copies it, the instruction's own condition from its bytes being in the code. -/
theorem MemcpyOk.repMovsOk {code : CodeMap} {mem : Ram} {src dst : BitVec 64} {n : Nat}
    (h : MemcpyOk code mem src dst n) {off size : Nat} {src' dst' count : BitVec 64}
    (hsrc : src' = src + BitVec.ofNat 64 off)
    (hdst : dst' = dst + BitVec.ofNat 64 off) (hlen : off + size * count.toNat ≤ n)
    {p : BitVec 64} {bytes : List UInt8} (hp : ∀ x ∈ codeRange p bytes, x ∈ code) :
    RepMovsOk code mem 0 src' dst' count size p bytes.length := by
  have hs := toNat_add_ofNat src (i := off) (by have := h.srcLow; omega)
  have hd := toNat_add_ofNat dst (i := off) (by have := h.dstLow; omega)
  subst hsrc hdst
  refine ⟨rfl, ?_, ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, fun x hx i hi => ?_⟩
  · have := h.srcLow
    omega
  · have := h.dstLow
    omega
  · rw [add_ofNat_add]
    exact h.srcMem _ (by omega)
  · rw [add_ofNat_add]
    exact h.dstMem _ (by omega)
  · have := h.disjoint
    omega
  · rw [hd]
    exact h.dstTables.sub (by omega) (by omega)
  · intro i hi j hj heq
    refine h.notCode _ (hp _ (mem_codeRange p bytes j hj)) (off + i) (by omega) ?_
    rw [← add_ofNat_add]
    exact heq.symm
  · rw [add_ofNat_add]
    exact h.notCode x hx _ (by omega)

/-- The guard of the `rep movsb` of `bytes` at `p` that copies the head of `h` bytes. -/
theorem MemcpyOk.repMovsOk_head {code : CodeMap} {mem : Ram} {src dst n h : BitVec 64}
    (hok : MemcpyOk code mem src dst n.toNat) (hh : h.toNat ≤ n.toNat) {p : BitVec 64}
    {bytes : List UInt8} (hp : ∀ x ∈ codeRange p bytes, x ∈ code) :
    RepMovsOk code mem 0 src dst h 1 p bytes.length :=
  hok.repMovsOk (off := 0) (by simp) (by simp) (by omega) hp

/-- The guard of the `rep movsq` of `bytes` at `p` that copies the quadwords after the head of `h`
bytes, in the memory the head's copy leaves. -/
theorem MemcpyOk.repMovsOk_quads {code : CodeMap} {mem : Ram} {src dst n h : BitVec 64}
    (hok : MemcpyOk code mem src dst n.toNat) (hh : h.toNat ≤ n.toNat) {p : BitVec 64}
    {bytes : List UInt8} (hp : ∀ x ∈ codeRange p bytes, x ∈ code) :
    RepMovsOk code (memCopy mem dst src h.toNat) 0 (src + BitVec.ofNat 64 h.toNat)
      (dst + BitVec.ofNat 64 h.toNat) ((n - h) >>> 3) 8 p bytes.length :=
  (hok.of_keepsPresent (memCopy_isSome _ _ _ _)).repMovsOk rfl rfl
    (by have := head_quads_tail hh; omega) hp

/-- The guard of the `rep movsb` of `bytes` at `p` that copies the tail after the head of `h` bytes
and the quadwords, in the memory their copies leave. -/
theorem MemcpyOk.repMovsOk_tail {code : CodeMap} {mem : Ram} {src dst n h : BitVec 64}
    (hok : MemcpyOk code mem src dst n.toNat) (hh : h.toNat ≤ n.toNat) {p : BitVec 64}
    {bytes : List UInt8} (hp : ∀ x ∈ codeRange p bytes, x ∈ code) :
    RepMovsOk code (memCopy (memCopy mem dst src h.toNat) (dst + BitVec.ofNat 64 h.toNat)
        (src + BitVec.ofNat 64 h.toNat) (8 * ((n - h) >>> 3).toNat)) 0
      (src + BitVec.ofNat 64 h.toNat + BitVec.ofNat 64 (8 * ((n - h) >>> 3).toNat))
      (dst + BitVec.ofNat 64 h.toNat + BitVec.ofNat 64 (8 * ((n - h) >>> 3).toNat))
      (BitVec.setWidth 64 (BitVec.setWidth 32 (n - h) &&& 7)) 1 p bytes.length :=
  (hok.of_keepsPresent fun x hx => memCopy_isSome _ _ _ _ x (memCopy_isSome _ _ _ _ x hx)).repMovsOk
    (add_ofNat_add _ _ _) (add_ofNat_add _ _ _) (by have := head_quads_tail hh; omega) hp

/-- The three copies, of a head of `h` bytes, the quadwords after it and the tail, are the copy of
the `n` bytes. -/
theorem MemcpyOk.memCopy_three {code : CodeMap} {mem : Ram} {src dst n h : BitVec 64}
    (hok : MemcpyOk code mem src dst n.toNat) (hh : h.toNat ≤ n.toNat) :
    memCopy (memCopy (memCopy mem dst src h.toNat) (dst + BitVec.ofNat 64 h.toNat)
        (src + BitVec.ofNat 64 h.toNat) (8 * ((n - h) >>> 3).toNat))
      (dst + BitVec.ofNat 64 h.toNat + BitVec.ofNat 64 (8 * ((n - h) >>> 3).toNat))
      (src + BitVec.ofNat 64 h.toNat + BitVec.ofNat 64 (8 * ((n - h) >>> 3).toNat))
      (BitVec.setWidth 64 (BitVec.setWidth 32 (n - h) &&& 7)).toNat =
      memCopy mem dst src n.toNat := by
  have hn := head_quads_tail hh
  have := hok.srcLow
  have := hok.dstLow
  have := hok.disjoint
  rw [memCopy_memCopy mem dst src h.toNat (8 * ((n - h) >>> 3).toNat) (by omega) (by omega)
    (by omega), add_ofNat_add, add_ofNat_add, memCopy_memCopy mem dst src _ _ (by omega) (by omega)
    (by omega), hn]

/-- **`memcpy`'s contract**, in every image that registers it at a placement where its code is
placed. -/
@[vm_spec "memcpy"]
theorem memcpy_satisfies (img : Image Ram) (π : Placement)
    (h : img.entry "memcpy" = some ⟨Lifted.Fn.memcpy.fn, π⟩)
    (hplaced : Lifted.Fn.memcpy.code.Placed π img.code) :
    Satisfies img "memcpy" (memcpySpec img.code) := by
  rintro ⟨_, _⟩ args mem ⟨rfl, rfl, hdf, hok, hap, hload, hlow⟩
  have hF : img.func "memcpy" = some (Lifted.Fn.memcpy.ir π) := Image.func_of_entry h
  refine ⟨_, ?o, (Thread.enterFn_of_func hF args mem []).trans
    (Thread.enter_of_blocks hF rfl args mem []), .done ?step, ?post⟩
  case step =>
    have hh := head_le (args[2].get 64)
      (BitVec.setWidth 64 (-BitVec.setWidth 32 (args[7].get 64) &&& 7))
    have h1 := hok.repMovsOk_head hh
      (hplaced.instr_bytes (j := 7) (bytes := [0xF3, 0xA4]) rfl)
    have h2 := hok.repMovsOk_quads hh
      (hplaced.instr_bytes (j := 11) (bytes := [0xF3, 0x48, 0xA5]) rfl)
    have h3 := hok.repMovsOk_tail hh
      (hplaced.instr_bytes (j := 14) (bytes := [0xF3, 0xA4]) rfl)
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at h1 h2 h3
    rw [Thread.blockStep_enter hF, Lifted.Fn.memcpy.b0_eval]
    simp only [hdf, h1, h2, h3, or_true, ↓reduceIte, hok.memCopy_three hh,
      loadOk_memCopy (src := args[6].get 64) hload hap, memLoad_memCopy (src := args[6].get 64) hap,
      hlow, and_self, Thread.transfer_returned, Thread.ret_nil]
    rfl
  case post =>
    refine ⟨rfl, rfl, ?_, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

/-- `memcpy`'s core (`FnCore`, `VM/Frame.lean`) in a program of code `code`: `memcpySpec` over an
activation `fr` (`dst` its RDI, `src` its RSI, `n` its RDX): from the copy allowed and the
destination apart from the return slot, it returns `dst` in RAX and the memory with the `n` bytes
copied, which are all it writes. -/
def memcpyCore (code : CodeMap) : FnCore where
  Ctx := Unit
  pre _ fr _ mem := MemcpyOk code mem fr.rsi fr.rdi fr.rdx.toNat ∧
    RangeApart fr.rdi fr.rdx.toNat fr.rsp 8
  post _ fr o := o.values[0] = ⟨64, fr.rdi⟩ ∧
    o.store = memCopy fr.original fr.rdi fr.rsi fr.rdx.toNat
  footprint _ fr := [⟨fr.rdi.toNat, fr.rdx.toNat⟩]

/-- **`memcpy`'s contract with its frame**, in every image that registers it at a placement where
its code is placed, with the ABI's shape (`FnCore.withAbiShape`) at its entry and its return:
`memcpy_satisfies` through `Satisfies.withFrame_of_flat`, then its one block keeping the shape
(`Satisfies.withAbiShape_of_returns`, `returns_widths` on its step equation), so that a caller that
calls again after `memcpy` meets the next callee's entry atoms. -/
@[vm_spec "memcpy"]
theorem memcpy_satisfies_framed (img : Image Ram) (π : Placement)
    (h : img.entry "memcpy" = some ⟨Lifted.Fn.memcpy.fn, π⟩)
    (hplaced : Lifted.Fn.memcpy.code.Placed π img.code) :
    Satisfies img "memcpy"
      (Lifted.Fn.memcpy.frameInfo.withFrame img.code (memcpyCore img.code).withAbiShape) := by
  refine Satisfies.framed_of_withAbiShape <| Satisfies.withAbiShape_of_returns ?_
    (Image.func_of_entry h) rfl fun args m hw => by
      rw [Lifted.Fn.memcpy.b0_eval]
      returns_widths hw
  refine Satisfies.withFrame_of_flat (kept := [3, 5, 12, 13, 14, 15, 22, 39, 50, 51])
    (P := fun args mem => MemcpyOk img.code mem (args[6].get 64) (args[7].get 64)
      (args[2].get 64).toNat ∧
        RangeApart (args[7].get 64) (args[2].get 64).toNat (args[4].get 64) 8)
    (Q := fun args mem o => o.values[0] = ⟨64, args[7].get 64⟩ ∧
      o.store = memCopy mem (args[7].get 64) (args[6].get 64) (args[2].get 64).toNat)
    ((memcpy_satisfies img π h hplaced).mono id
      (fun _ _ _ ⟨h1, h2, h3, ⟨h4, h5⟩, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩)
      fun _ _ ⟨h0, h4, hk, ht, hs⟩ => ⟨⟨h0, hs⟩, h4, hk, ht⟩) (by decide) ?_ ?_
  · intro fr _ args hget
    simp only [hget 2 (by decide) (by decide), hget 4 (by decide) (by decide),
      hget 6 (by decide) (by decide), hget 7 (by decide) (by decide), Activation.entryReg]
    exact id
  · rintro fr _ args hget ⟨hok, -⟩ o
    simp only [hget 2 (by decide) (by decide), hget 6 (by decide) (by decide),
      hget 7 (by decide) (by decide), Activation.entryReg]
    rintro ⟨h0, hs⟩
    refine ⟨?_, h0, hs⟩
    rw [hs]
    exact (Refine.RamWriteFrame.refl _ _).memCopy _
      (Refine.InRegions.of_mem List.mem_cons_self (by have := hok.dstLow; omega))

/-! ## What `memcpy` reads -/

open X86Proofs.Refine (AgreeOn agreeOn_cons)

/-- `memcpy`'s read set and footprint (`FnReads`, `VM/ReadSets.lean`), of its entry registers
(`dst` its RDI, `src` its RSI, `n` its RDX): it reads the `n` bytes at `src` and its return slot,
the 8 bytes at RSP, and writes the `n` bytes at `dst`. -/
def memcpyReads : FnReads where
  reads args := [⟨(args[6].get 64).toNat, (args[2].get 64).toNat⟩, ⟨(args[4].get 64).toNat, 8⟩]
  footprint args := [⟨(args[7].get 64).toNat, (args[2].get 64).toNat⟩]

/-- **A copy in two memories that agree on its source** (`len` bytes `off` bytes into a region
`⟨b.toNat, k⟩` of `S`, modulo `2 ^ 64`): they agree on `S` and on the `len` bytes copied to
`dst`. -/
theorem agreeOn_memCopy {S : List Prelude.MemoryRegion} {m₁ m₂ : Ram} (h : AgreeOn S m₁ m₂)
    {b : BitVec 64} {k : Nat} (hr : ⟨b.toNat, k⟩ ∈ S) (dst : BitVec 64) {off len : Nat}
    (hlen : off + len ≤ k) :
    AgreeOn (⟨dst.toNat, len⟩ :: S) (memCopy m₁ dst (b + BitVec.ofNat 64 off) len)
      (memCopy m₂ dst (b + BitVec.ofNat 64 off) len) := by
  have hl := h.memLoad_at hr off (n := 8 * len) (by omega)
  rw [memCopy_eq_memStore, memCopy_eq_memStore, hl]
  have := h.memStore_cons dst (memLoad m₂ (b + BitVec.ofNat 64 off) (8 * len))
  rwa [show 8 * len / 8 = len by omega] at this

/-- `agreeOn_memCopy` from the region's start. -/
theorem agreeOn_memCopy_start {S : List Prelude.MemoryRegion} {m₁ m₂ : Ram} (h : AgreeOn S m₁ m₂)
    {b : BitVec 64} {k : Nat} (hr : ⟨b.toNat, k⟩ ∈ S) (dst : BitVec 64) {len : Nat}
    (hlen : len ≤ k) :
    AgreeOn (⟨dst.toNat, len⟩ :: S) (memCopy m₁ dst b len) (memCopy m₂ dst b len) := by
  have := agreeOn_memCopy h hr dst (off := 0) (len := len) (by omega)
  simpa using this

/-- **`memcpy`'s three copies in two memories that agree on the source**: a head of `h` bytes, the
quadwords after it, the tail (as its step equation writes them), from memories that agree on the
`n` bytes at `src` and on `rest`, leave memories that agree on the `n` bytes at `dst`, the source
and `rest`. -/
theorem agreeOn_memCopy_three {m₁ m₂ : Ram} {src dst n h : BitVec 64}
    {rest : List Prelude.MemoryRegion} (hh : h.toNat ≤ n.toNat)
    (hag : AgreeOn (⟨src.toNat, n.toNat⟩ :: rest) m₁ m₂) :
    AgreeOn (⟨dst.toNat, n.toNat⟩ :: ⟨src.toNat, n.toNat⟩ :: rest)
      (memCopy (memCopy (memCopy m₁ dst src h.toNat) (dst + BitVec.ofNat 64 h.toNat)
          (src + BitVec.ofNat 64 h.toNat) (8 * ((n - h) >>> 3).toNat))
        (dst + BitVec.ofNat 64 h.toNat + BitVec.ofNat 64 (8 * ((n - h) >>> 3).toNat))
        (src + BitVec.ofNat 64 h.toNat + BitVec.ofNat 64 (8 * ((n - h) >>> 3).toNat))
        (BitVec.setWidth 64 (BitVec.setWidth 32 (n - h) &&& 7)).toNat)
      (memCopy (memCopy (memCopy m₂ dst src h.toNat) (dst + BitVec.ofNat 64 h.toNat)
          (src + BitVec.ofNat 64 h.toNat) (8 * ((n - h) >>> 3).toNat))
        (dst + BitVec.ofNat 64 h.toNat + BitVec.ofNat 64 (8 * ((n - h) >>> 3).toNat))
        (src + BitVec.ofNat 64 h.toNat + BitVec.ofNat 64 (8 * ((n - h) >>> 3).toNat))
        (BitVec.setWidth 64 (BitVec.setWidth 32 (n - h) &&& 7)).toNat) := by
  have hn := head_quads_tail hh
  generalize hq : 8 * ((n - h) >>> 3).toNat = q at hn ⊢
  generalize ht : (BitVec.setWidth 64 (BitVec.setWidth 32 (n - h) &&& 7)).toNat = t at hn ⊢
  have hs : ⟨src.toNat, n.toNat⟩ ∈ (⟨src.toNat, n.toNat⟩ :: rest : List Prelude.MemoryRegion) :=
    List.mem_cons_self
  have h1 := agreeOn_memCopy_start hag hs dst (len := h.toNat) (by omega)
  have h2 := agreeOn_memCopy h1 (List.mem_cons_of_mem _ hs) (dst + BitVec.ofNat 64 h.toNat)
    (off := h.toNat) (len := q) (by omega)
  have h3 := agreeOn_memCopy h2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
    (dst + BitVec.ofNat 64 h.toNat + BitVec.ofNat 64 q) (off := h.toNat + q) (len := t) (by omega)
  rw [← add_ofNat_add src] at h3
  obtain ⟨d3, h3⟩ := agreeOn_cons.1 h3
  obtain ⟨d2, h3⟩ := agreeOn_cons.1 h3
  obtain ⟨d1, h3⟩ := agreeOn_cons.1 h3
  have j1 : AgreeOn (⟨dst.toNat, h.toNat + q⟩ :: []) _ _ :=
    AgreeOn.join (agreeOn_cons.2 ⟨d1, agreeOn_cons.2 ⟨d2, .nil _ _⟩⟩)
  have d3' := d3.of_within (small := [⟨(dst + BitVec.ofNat 64 (h.toNat + q)).toNat, t⟩])
    fun r hr => by
      rcases List.mem_singleton.1 hr with rfl
      exact ⟨_, List.mem_cons_self, Nat.le_of_eq (by rw [add_ofNat_add]),
        Nat.le_of_eq (by rw [add_ofNat_add])⟩
  have j2 : AgreeOn (⟨dst.toNat, h.toNat + q + t⟩ :: []) _ _ :=
    AgreeOn.join (agreeOn_cons.2 ⟨j1, agreeOn_cons.2 ⟨d3', .nil _ _⟩⟩)
  rw [hn] at j2
  exact agreeOn_cons.2 ⟨j2, h3⟩

/-- **`memcpy` reads only its source and its return slot** (`Satisfies₂`, `VM/ReadSets.lean`), in
every image that registers it: two runs entered with the same registers, from memories that agree
on `memcpyReads.reads`, return the same registers and tag and the same bytes at `dst`. -/
theorem memcpy_reads (img : Image Ram) (π : Placement)
    (h : img.entry "memcpy" = some ⟨Lifted.Fn.memcpy.fn, π⟩) :
    Satisfies₂ img "memcpy" memcpyReads := by
  intro args m₁ m₂ t₁ t₂ o₁ o₂ hag ht₁ he₁ ht₂ he₂
  have hF : img.func "memcpy" = some (Lifted.Fn.memcpy.ir π) := Image.func_of_entry h
  rw [(Thread.enterFn_of_func hF args _ []).trans (Thread.enter_of_blocks hF rfl args _ [])]
    at ht₁ ht₂
  cases ht₁
  cases ht₂
  -- each run returns its block's output: the step equation's four guards peeled
  have hret (m : Ram) (o : CFG.Output Value Ram Reg.count)
      (he : Thread.Exec img ⟨"memcpy", 0, 0, ⟨args, Lifted.Fn.memcpy.b0 π, m⟩, []⟩ o) :
      Thread.transfer img "memcpy" 0 [] ((Lifted.Fn.memcpy.b0 π).eval (dialect img.code) args m) =
        .done o := by
    have he := he.eval_of_enter hF fun u hu => by
      rw [Lifted.Fn.memcpy.b0_eval] at hu
      replace hu := Thread.transfer_of_ite hu nofun
      replace hu := Thread.transfer_of_ite hu nofun
      replace hu := Thread.transfer_of_ite hu nofun
      replace hu := Thread.transfer_of_ite hu nofun
      simp only [Thread.transfer_returned, Thread.ret_nil] at hu
      cases hu
    rw [he, Thread.transfer_returned, Thread.ret_nil]
  have r₁ := hret m₁ o₁ he₁
  have r₂ := hret m₂ o₂ he₂
  rw [Lifted.Fn.memcpy.b0_eval] at r₁ r₂
  replace r₁ := Thread.transfer_of_ite r₁ nofun
  replace r₁ := Thread.transfer_of_ite r₁ nofun
  replace r₁ := Thread.transfer_of_ite r₁ nofun
  replace r₁ := Thread.transfer_of_ite r₁ nofun
  replace r₂ := Thread.transfer_of_ite r₂ nofun
  replace r₂ := Thread.transfer_of_ite r₂ nofun
  replace r₂ := Thread.transfer_of_ite r₂ nofun
  replace r₂ := Thread.transfer_of_ite r₂ nofun
  simp only [Thread.transfer_returned, Thread.ret_nil, Thread.Outcome.done.injEq] at r₁ r₂
  subst r₁ r₂
  have key := agreeOn_memCopy_three (dst := args[7].get 64)
    (head_le (args[2].get 64) (BitVec.setWidth 64 (-BitVec.setWidth 32 (args[7].get 64) &&& 7)))
    hag
  refine ⟨rfl, ?_, key.of_subset (List.cons_subset.2 ⟨List.mem_cons_self, List.nil_subset _⟩)⟩
  exact congrArg (fun x => some (⟨64, x⟩ : Value))
    (key.memLoad_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (by decide))

end X86Proofs.UserProofs.Memcpy
