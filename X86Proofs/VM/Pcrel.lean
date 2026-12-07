import X86Proofs.VM.Placed
import X86Proofs.Step.FetchImm

/-!
# PC-relative relocations at every placement

What the certificate of a function that calls others,
written once for every placement (`tools/lift/generic.py`), needs of its `pc32` and `plt32`
relocations, when the placement `π` is a variable. `VM/Placed.lean` covers a self-contained
function's (no relocation); a pilot of the plan's fragments (R13, since deleted) found these lemmas.

- **A branch's target** (`FuncCode.Placed.pcrel_eq_sym`, `branchTarget_eq_sym`): the end of an
  instruction plus its sign-extended field is the symbol's address, from `Placed`'s fit (its second
  part) and the instruction ending where the addend says (decided on the literal offsets). A
  direct call's or jump's target `π.sym g` comes from it; its bound below 4 GiB from the fragment
  (`VmEnvironmentFragment.CalleesBelow`).
- **A direct call's step** (`call_step_fn`): the step theorem states its target and return
  address as `branchTarget p 5 (sext d)` and `p + 5`, the block as `π.sym g` and `π.pc code (j+1)`.
- **A relocated field's bytes** (`Placement.field_eq_immBytes`, `FuncCode.fill_rel32`): a 4-byte
  field of the code placed at `π` is the instruction's immediate `immBytes 32 (π.rel32 fc r)`, the
  form the step theorems state an instruction's bytes in; a block's bytes are its slice of the code
  with every field so (`FuncCode.Placed.block_bytes_rel32`, the slice by the kernel).
- **An instruction's bytes through its operand** (`InstrSpec.ofBytes`): a step theorem states a
  RIP-relative operand's bytes through it (`0xFF :: am.modrm 4 :: am.tail`), which the elaborator
  does not evaluate while the displacement is `π.rel32 code r`; the certificate states them as
  `immBytes 32 (π.rel32 code r)` and converts, the kernel checking the equation (`kernel_rfl`).

An instruction's RIP-relative operand needs nothing more: its block's effect reads
`.rip (π.rel32 code r)`, and the step theorem applies at that displacement, its decided hypotheses
reading the instruction's REX and ModRM bytes, not the displacement. Nor does an immediate or a
displacement of an absolute relocation (`abs32`, `abs32s`: `tools/lift/symbols.py`), whose operand
is `π.rel32 code r` in the block: a proof about the function reads the address it holds from
`Placed`'s fit (`FuncCode.Placed.abs32s_eq_sym`, `abs32_eq_sym`).
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

/-! ## A branch's target -/

/-- A PC-relative relocation's fit: the 32-bit field, sign-extended, is the 64-bit value. -/
theorem RelocKind.fits_pcrel {k : RelocKind} (hk : k = .pc32 ∨ k = .plt32) {v : BitVec 64}
    (h : k.fits v = true) : (v.setWidth 32).signExtend 64 = v := by
  rcases hk with rfl | rfl <;> simpa [RelocKind.fits] using h

/-- **The `pc32` step.** A PC-relative relocation `rl` (relocation `r` of the code) whose field
fits, read by instruction `j` of `len` bytes that ends where the addend says
(`offsets j + len = offset - addend`, the field the last 4 bytes of the instruction for addend
`-4`): the end of the instruction plus the sign-extended field is the symbol's address. -/
theorem FuncCode.Placed.pcrel_eq_sym {fc : FuncCode} {π : Placement} {code : CodeMap}
    (h : fc.Placed π code) {r : Nat} {rl : Reloc} (hrl : fc.relocs[r]? = some rl)
    (hk : rl.kind = .pc32 ∨ rl.kind = .plt32) {j len : Nat}
    (hend : BitVec.ofNat 64 (fc.offsets.get j) + BitVec.ofNat 64 len =
      BitVec.ofNat 64 rl.offset - BitVec.ofInt 64 rl.addend) :
    π.pc fc j + BitVec.ofNat 64 len + (π.rel32 fc r).signExtend 64 = π.sym rl.sym := by
  have hget : fc.relocs.getD r default = rl := by
    simp [List.getD_eq_getElem?_getD, hrl]
  have hfit := RelocKind.fits_pcrel hk (h.2.1 rl (List.mem_of_getElem? hrl))
  simp only [Placement.rel32, hget, hfit]
  have hv : π.relocValue rl =
      π.sym rl.sym + BitVec.ofInt 64 rl.addend - (π.base + BitVec.ofNat 64 rl.offset) := by
    rcases hk with hk | hk <;> simp [Placement.relocValue, hk]
  rw [hv, Placement.pc]
  generalize BitVec.ofNat 64 (fc.offsets.get j) = J at hend ⊢
  generalize BitVec.ofNat 64 len = L at hend ⊢
  generalize BitVec.ofNat 64 rl.offset = O at hend ⊢
  generalize BitVec.ofInt 64 rl.addend = A at hend ⊢
  grind

/-- **A RIP-relative operand at an offset from its symbol.** A PC-relative relocation `rl`
(relocation `r` of the code) whose field fits, read by instruction `j` of `len` bytes: the end of
the instruction plus the sign-extended field is the symbol's address plus `k`, the addend less the
field's distance from the instruction's start to its end (`offsets j + len - offset + addend`,
decided on the literal offsets). musl's `mov __libc+0x14(%rip), %rax`, whose field is the last 4
bytes of a 7-byte instruction, reads `__libc + 0x18`. -/
theorem FuncCode.Placed.pcrel_eq_sym_add {fc : FuncCode} {π : Placement} {code : CodeMap}
    (h : fc.Placed π code) {r : Nat} {rl : Reloc} (hrl : fc.relocs[r]? = some rl)
    (hk : rl.kind = .pc32 ∨ rl.kind = .plt32) {j : Nat} {len k : BitVec 64}
    (hend : BitVec.ofNat 64 (fc.offsets.get j) + len - BitVec.ofNat 64 rl.offset +
      BitVec.ofInt 64 rl.addend = k) :
    π.pc fc j + len + (π.rel32 fc r).signExtend 64 = π.sym rl.sym + k := by
  have hget : fc.relocs.getD r default = rl := by
    simp [List.getD_eq_getElem?_getD, hrl]
  have hfit := RelocKind.fits_pcrel hk (h.2.1 rl (List.mem_of_getElem? hrl))
  simp only [Placement.rel32, hget, hfit]
  have hv : π.relocValue rl =
      π.sym rl.sym + BitVec.ofInt 64 rl.addend - (π.base + BitVec.ofNat 64 rl.offset) := by
    rcases hk with hk | hk <;> simp [Placement.relocValue, hk]
  rw [hv, Placement.pc, ← hend]
  generalize BitVec.ofNat 64 (fc.offsets.get j) = J
  generalize BitVec.ofNat 64 rl.offset = O
  generalize BitVec.ofInt 64 rl.addend = A
  generalize π.base = B
  generalize π.sym rl.sym = S
  grind

/-- A relative branch's target through a fitting `plt32`/`pc32` field: `branchTarget` of the
instruction is the symbol's address. The certificate's `htgt`, by
`hplaced.branchTarget_eq_sym (r := r) rfl (.inr rfl) (by kernel_decide)`. -/
theorem FuncCode.Placed.branchTarget_eq_sym {fc : FuncCode} {π : Placement} {code : CodeMap}
    (h : fc.Placed π code) {r : Nat} {rl : Reloc} (hrl : fc.relocs[r]? = some rl)
    (hk : rl.kind = .pc32 ∨ rl.kind = .plt32) {j len : Nat}
    (hend : BitVec.ofNat 64 (fc.offsets.get j) + BitVec.ofNat 64 len =
      BitVec.ofNat 64 rl.offset - BitVec.ofInt 64 rl.addend) :
    branchTarget (π.pc fc j) len ((π.rel32 fc r).signExtend 64) = π.sym rl.sym :=
  h.pcrel_eq_sym hrl hk hend

/-- A direct call's step with its target and return address as the block states them: the step
theorem states them as `branchTarget p 5 (sext d)` and `p + 5` (`call_rel32_effect_step`), the
block as `π.sym g` (`FuncCode.Placed.branchTarget_eq_sym`) and `π.pc code (j + 1)`
(`Placement.add_eq_pc`). -/
theorem call_step_fn [Bindings] {pre : RamState → Prop} {code : CodeMap} {t t' a b : BitVec 64}
    (hs : StepEffect pre code (callEffect (fun _ => t) a)) (ht : t = t') (h : a = b) :
    StepEffect pre code (callEffect (fun _ => t') b) :=
  ht ▸ h ▸ hs

/-! ## A relocated field's bytes -/

/-- A 4-byte field's bytes are the little-endian bytes of its 32 bits. -/
theorem Placement.field_eq_immBytes (π : Placement) {rl : Reloc} (hk : rl.kind.size = 4) :
    π.field rl = immBytes 32 ((π.relocValue rl).setWidth 32) := by
  simp only [Placement.field, hk, immBytes]
  refine List.map_congr_left fun i hi => ?_
  have hi : i < 4 := by simpa using hi
  apply UInt8.toNat_inj.mp
  simp only [immByte, UInt8.toNat_ofNat', UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat,
    BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  generalize (π.relocValue rl).toNat = v
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> omega

/-- The filled code of a function with one relocation: its field written into the bytes. -/
theorem FuncCode.fill_one {fc : FuncCode} {rl : Reloc} (h : fc.relocs = [rl]) (π : Placement) :
    fc.fill π = patchBytes fc.bytes rl.offset (π.field rl) := by
  simp [FuncCode.fill, h]

/-- The filled code of a function with one 4-byte relocation (relocation 0): its field is the
immediate `π.rel32 fc 0`, as the step theorems state an instruction's bytes. -/
theorem FuncCode.fill_one_rel32 {fc : FuncCode} {rl : Reloc} (h : fc.relocs = [rl])
    (hk : rl.kind.size = 4) (π : Placement) :
    fc.fill π = patchBytes fc.bytes rl.offset (immBytes 32 (π.rel32 fc 0)) := by
  rw [fill_one h, Placement.field_eq_immBytes π hk, Placement.rel32, h]
  rfl

/-- `bytes` with the fields of the relocations `rls`, relocations `r`, `r + 1`, … of `fc`, written
in, each as the instruction's immediate `immBytes 32 (π.rel32 fc r)`. -/
def FuncCode.fillRel32From (fc : FuncCode) (π : Placement) :
    List UInt8 → List Reloc → Nat → List UInt8
  | bytes, [], _ => bytes
  | bytes, rl :: rls, r =>
    fc.fillRel32From π (patchBytes bytes rl.offset (immBytes 32 (π.rel32 fc r))) rls (r + 1)

/-- The code placed at `π`, each relocation's field the instruction's immediate
`immBytes 32 (π.rel32 fc r)` (`fill_rel32`). -/
def FuncCode.fillRel32 (fc : FuncCode) (π : Placement) : List UInt8 :=
  fc.fillRel32From π fc.bytes fc.relocs 0

/-- **The filled code of a function whose relocations' fields are 4 bytes** (`pc32`, `plt32`,
`abs32`): each field is the immediate `immBytes 32 (π.rel32 fc r)`, as the step theorems state an
instruction's bytes, whatever the placement. -/
theorem FuncCode.fill_rel32 {fc : FuncCode} (hk : ∀ rl ∈ fc.relocs, rl.kind.size = 4)
    (π : Placement) : fc.fill π = fc.fillRel32 π := by
  unfold FuncCode.fill FuncCode.fillRel32
  suffices h : ∀ (rls : List Reloc) (r : Nat) (bytes : List UInt8), fc.relocs.drop r = rls →
      (∀ rl ∈ rls, rl.kind.size = 4) →
      rls.foldl (fun bytes rl => patchBytes bytes rl.offset (π.field rl)) bytes =
        fc.fillRel32From π bytes rls r from
    h fc.relocs 0 fc.bytes List.drop_zero hk
  intro rls
  induction rls with
  | nil => intro _ _ _ _; rfl
  | cons rl rls ih =>
    intro r bytes hd hks
    have hget : fc.relocs.getD r default = rl := by
      have h0 := congrArg (·[0]?) hd
      simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h0
      simp [List.getD_eq_getElem?_getD, h0]
    have hd' : fc.relocs.drop (r + 1) = rls := by
      rw [← List.tail_drop, hd]
      rfl
    have hw : (π.relocValue rl).setWidth 32 = π.rel32 fc r := by
      simp only [Placement.rel32, hget]
    rw [List.foldl_cons, FuncCode.fillRel32From,
      Placement.field_eq_immBytes π (hks rl (.head _)), hw]
    exact ih (r + 1) _ hd' fun x hx => hks x (.tail _ hx)

/-- The bytes of block `b` of placed code whose relocations' fields are 4 bytes: its slice of the
code with each field the instruction's immediate (`FuncCode.fill_rel32`), by the kernel on the
literal code (`hb`, `kernel_rfl`), the fields' bytes `immBytes 32 (π.rel32 fc r)` on both sides. -/
theorem FuncCode.Placed.block_bytes_rel32 {fc : FuncCode} {π : Placement} {code : CodeMap}
    (h : fc.Placed π code) (hk : ∀ rl ∈ fc.relocs, rl.kind.size = 4) {b : Nat}
    {bytes : List UInt8}
    (hb : ((fc.fillRel32 π).drop (fc.offsets.get (fc.firsts.get b))).take bytes.length = bytes) :
    ∀ x ∈ codeRange (π.blockAddr fc b) bytes, x ∈ code :=
  h.block_bytes (by rw [FuncCode.fill_rel32 hk]; exact hb)

/-! ## An absolute field's address -/

/-- **An `abs32s` field's address.** A field of a relocation `rl` of kind `abs32s` (relocation `r`
of the code: `R_X86_64_32S`, an immediate or displacement the instruction sign-extends, as
`mov $foo, %rax`) whose value fits, sign-extended, is the symbol's address plus the addend. -/
theorem FuncCode.Placed.abs32s_eq_sym {fc : FuncCode} {π : Placement} {code : CodeMap}
    (h : fc.Placed π code) {r : Nat} {rl : Reloc} (hrl : fc.relocs[r]? = some rl)
    (hk : rl.kind = .abs32s) :
    (π.rel32 fc r).signExtend 64 = π.sym rl.sym + BitVec.ofInt 64 rl.addend := by
  have hget : fc.relocs.getD r default = rl := by
    simp [List.getD_eq_getElem?_getD, hrl]
  have hfit := h.2.1 rl (List.mem_of_getElem? hrl)
  have hv : π.relocValue rl = π.sym rl.sym + BitVec.ofInt 64 rl.addend := by
    simp [Placement.relocValue, hk]
  rw [hk] at hfit
  simp only [RelocKind.fits, decide_eq_true_eq] at hfit
  simp only [Placement.rel32, hget]
  rw [hfit, hv]

/-- **An `abs32` field's address.** A field of a relocation `rl` of kind `abs32` (relocation `r`
of the code: `R_X86_64_32`, an immediate the instruction zero-extends, as `mov $foo, %eax`) whose
value fits, zero-extended, is the symbol's address plus the addend. -/
theorem FuncCode.Placed.abs32_eq_sym {fc : FuncCode} {π : Placement} {code : CodeMap}
    (h : fc.Placed π code) {r : Nat} {rl : Reloc} (hrl : fc.relocs[r]? = some rl)
    (hk : rl.kind = .abs32) :
    (π.rel32 fc r).setWidth 64 = π.sym rl.sym + BitVec.ofInt 64 rl.addend := by
  have hget : fc.relocs.getD r default = rl := by
    simp [List.getD_eq_getElem?_getD, hrl]
  have hfit := h.2.1 rl (List.mem_of_getElem? hrl)
  have hv : π.relocValue rl = π.sym rl.sym + BitVec.ofInt 64 rl.addend := by
    simp [Placement.relocValue, hk]
  rw [hk] at hfit
  simp only [RelocKind.fits, Nat.blt_eq] at hfit
  simp only [Placement.rel32, hget, ← hv]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt hfit, Nat.mod_eq_of_lt (by omega)]

/-- An instruction's spec at bytes equal to its own (module docstring): the step theorem's bytes
through its operand, converted to the certificate's `immBytes 32 (π.rel32 code r)` by an equation
the kernel checks (`kernel_rfl`). -/
theorem InstrSpec.ofBytes [Bindings] {p : BitVec 64} {ib ib' : List UInt8}
    {pre : RamState → Prop} {e : RamState → Effect} {R : List Reg} {F : List StatusFlag}
    {cs : List Component} (spec : InstrSpec p ib pre e R F cs) (h : ib = ib') :
    InstrSpec p ib' pre e R F cs :=
  h ▸ spec

end X86Proofs.VM
