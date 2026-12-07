import X86Proofs.Step.PrefixScan
import X86Proofs.Step.FetchImm
import X86Proofs.Step.Decode.Legacy0

/-!
# Decoding at an offset of the instruction

The decoder's dispatch on the opcode byte at offset `j` of the instruction at RIP, from the state
the prefix scan hands over, for any machine with a memory model:

- `decodeLegacy0_run_of_modrm_at`: `Decode_Legacy_0` fetches the opcode and the ModRM byte after
  it and runs the form; `decodeLegacy0_run_of_modrm_at_partial` for a decoder that may diverge;
- `decodeLegacy1_run_of_modrm_at`, `decodeLegacy1_run_of_modrm_at_controls`,
  `decodeLegacy1_run_of_modrm_at_controls_partial`, `decodeLegacy1_run_at`: the same for
  `Decode_Legacy_1` on the second byte of a `0F` opcode;
- `getElem?_pre_op`, `getElem?_pre_modrm`, `getElem?_pre_tail`, `getElem?_pre_imm`,
  `getElem?_pre_esc_op`, `getElem?_pre_esc_modrm`: the bytes of `pre ++ op :: modrm :: rest` and
  of `pre ++ 0x0F :: op :: modrm :: rest` by offset.

`Step/MemOperand.lean` adds the address computation of a memory operand, which is the bare
machine's so far.
-/

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

/--
The opcode at offset `j` of the instruction at RIP (`bytes`, below the model's limit) and the ModRM byte
after it, for an opcode whose `Decode_Legacy_0` dispatch is `hdisp` and whose decoder, given the
ModRM fetch, is `hdec`: from the state after `j + 1` fetches, `Decode_Legacy_0` at RIP + `j`
fetches both bytes and runs `form` from the state after `j + 3` fetches.
-/
theorem decodeLegacy0_run_of_modrm_at [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (bytes : List UInt8)
    (j : Nat) (op modrm : UInt8) (hcode : BytesAt s s.RIP bytes)
    (hlow : s.RIP.toNat + bytes.length ≤ memoryLimit σ) (hop : bytes[j]? = some op)
    (hm : bytes[j + 1]? = some modrm) (hj : j + 1 < 15) (ctx : Instruction_Context)
    (dec form : X86.Runtime.SpecM X86.Exception (X86.State σ) Unit)
    (hdisp : ∀ a u : (X86.State σ),
      (Mem_Fetch (BitVec.add s.RIP (BitVec.ofNat 64 j)) 8).run a = (.ok op.toBitVec, u) →
      In64BitMode u →
      (Decode_Legacy_0 (BitVec.add s.RIP (BitVec.ofNat 64 j)) ctx).run a = some (dec.run u))
    (hdec : ∀ a u : (X86.State σ),
      (Mem_Fetch (BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 j)) 1#64) 8).run a =
        (.ok modrm.toBitVec, u) → In64BitMode u → DecoderFeatures u → dec.run a = form.run u) :
    (Decode_Legacy_0 (BitVec.add s.RIP (BitVec.ofNat 64 j)) ctx).run
        (afterFetches (beforeFetch s) (j + 1)) =
      some (form.run (afterFetches (beforeFetch s) (j + 3))) := by
  have hf := h.fetchReady
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP bytes := hcode
  obtain ⟨hj0, hop'⟩ := List.getElem?_eq_some_iff.mp hop
  obtain ⟨hj1, hm'⟩ := List.getElem?_eq_some_iff.mp hm
  have f1 := memFetch_run_of_bytesAt (beforeFetch s) (j + 1) hf hc hlow j hj0 (by omega)
  have f2 := memFetch_run_of_bytesAt (beforeFetch s) (j + 2) hf hc hlow (j + 1) hj1 (by omega)
  rw [hop'] at f1
  rw [hm', ← add_ofNat_add] at f2
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hfeatures : DecoderFeatures (afterFetches (beforeFetch s) (j + 3)) :=
    DecoderFeatures.of_sameControls (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      h.features
  rw [hdisp _ _ f1 (hmode _), hdec _ _ f2 (hmode _) hfeatures]

/--
`decodeLegacy0_run_of_modrm_at` for the `0F` map: the second opcode byte at offset `j` of the
instruction at RIP (`bytes`, below the model's limit, `j` the number of bytes before it, `0F` included) and
the ModRM byte after it, for an opcode whose `Decode_Legacy_1` dispatch is `hdisp` and whose
decoder, given the ModRM fetch, is `hdec`: from the state after `j + 1` fetches,
`Decode_Legacy_1` at RIP + `j` fetches both bytes and runs `form` from the state after `j + 3`
fetches.
-/
theorem decodeLegacy1_run_of_modrm_at [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s) (bytes : List UInt8)
    (j : Nat) (op modrm : UInt8) (hcode : BytesAt s s.RIP bytes)
    (hlow : s.RIP.toNat + bytes.length ≤ memoryLimit σ) (hop : bytes[j]? = some op)
    (hm : bytes[j + 1]? = some modrm) (hj : j + 1 < 15) (ctx : Instruction_Context)
    (dec form : X86.Runtime.SpecM X86.Exception (X86.State σ) Unit)
    (hdisp : ∀ a u : (X86.State σ),
      (Mem_Fetch (BitVec.add s.RIP (BitVec.ofNat 64 j)) 8).run a = (.ok op.toBitVec, u) →
      In64BitMode u →
      (Decode_Legacy_1 (BitVec.add s.RIP (BitVec.ofNat 64 j)) ctx).run a = some (dec.run u))
    (hdec : ∀ a u : (X86.State σ),
      (Mem_Fetch (BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 j)) 1#64) 8).run a =
        (.ok modrm.toBitVec, u) → In64BitMode u → DecoderFeatures u → dec.run a = form.run u) :
    (Decode_Legacy_1 (BitVec.add s.RIP (BitVec.ofNat 64 j)) ctx).run
        (afterFetches (beforeFetch s) (j + 1)) =
      some (form.run (afterFetches (beforeFetch s) (j + 3))) := by
  have hf := h.fetchReady
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP bytes := hcode
  obtain ⟨hj0, hop'⟩ := List.getElem?_eq_some_iff.mp hop
  obtain ⟨hj1, hm'⟩ := List.getElem?_eq_some_iff.mp hm
  have f1 := memFetch_run_of_bytesAt (beforeFetch s) (j + 1) hf hc hlow j hj0 (by omega)
  have f2 := memFetch_run_of_bytesAt (beforeFetch s) (j + 2) hf hc hlow (j + 1) hj1 (by omega)
  rw [hop'] at f1
  rw [hm', ← add_ofNat_add] at f2
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hfeatures : DecoderFeatures (afterFetches (beforeFetch s) (j + 3)) :=
    DecoderFeatures.of_sameControls (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      h.features
  rw [hdisp _ _ f1 (hmode _), hdec _ _ f2 (hmode _) hfeatures]

/--
`Decode_Legacy_1` at the second opcode byte `op` (at offset `j` of `bytes`) of an instruction with
no ModRM byte (`0F 77`, EMMS): the dispatch (`hdisp`) fetches `op` and runs the opcode decoder
`dec` from the state after that fetch, which is the state after `j + 2` fetches.
-/
theorem decodeLegacy1_run_at [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (bytes : List UInt8) (j : Nat) (op : UInt8) (hcode : BytesAt s s.RIP bytes)
    (hlow : s.RIP.toNat + bytes.length ≤ memoryLimit σ) (hop : bytes[j]? = some op) (hj : j < 15)
    (ctx : Instruction_Context) (dec : X86.Runtime.SpecM X86.Exception (X86.State σ) Unit)
    (hdisp : ∀ a u : (X86.State σ),
      (Mem_Fetch (BitVec.add s.RIP (BitVec.ofNat 64 j)) 8).run a = (.ok op.toBitVec, u) →
      In64BitMode u →
      (Decode_Legacy_1 (BitVec.add s.RIP (BitVec.ofNat 64 j)) ctx).run a = some (dec.run u)) :
    (Decode_Legacy_1 (BitVec.add s.RIP (BitVec.ofNat 64 j)) ctx).run
        (afterFetches (beforeFetch s) (j + 1)) =
      some (dec.run (afterFetches (beforeFetch s) (j + 2))) := by
  have hf := h.fetchReady
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP bytes := hcode
  obtain ⟨hj0, hop'⟩ := List.getElem?_eq_some_iff.mp hop
  have f1 := memFetch_run_of_bytesAt (beforeFetch s) (j + 1) hf hc hlow j hj0 (by omega)
  rw [hop'] at f1
  exact hdisp _ _ f1 (in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma)

/--
`decodeLegacy1_run_of_modrm_at` for an opcode decoder that needs more of the state than
`DecoderFeatures` (an SSE decoder reads the SSE or SSE2 CPUID feature): `hdec` is also given
`SameControls s u`, from which any CPUID feature reported at `s` is reported at `u`
(`reportsCPUFeature_of_sameControls`).
-/
theorem decodeLegacy1_run_of_modrm_at_controls [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (bytes : List UInt8) (j : Nat) (op modrm : UInt8) (hcode : BytesAt s s.RIP bytes)
    (hlow : s.RIP.toNat + bytes.length ≤ memoryLimit σ) (hop : bytes[j]? = some op)
    (hm : bytes[j + 1]? = some modrm) (hj : j + 1 < 15) (ctx : Instruction_Context)
    (dec form : X86.Runtime.SpecM X86.Exception (X86.State σ) Unit)
    (hdisp : ∀ a u : (X86.State σ),
      (Mem_Fetch (BitVec.add s.RIP (BitVec.ofNat 64 j)) 8).run a = (.ok op.toBitVec, u) →
      In64BitMode u →
      (Decode_Legacy_1 (BitVec.add s.RIP (BitVec.ofNat 64 j)) ctx).run a = some (dec.run u))
    (hdec : ∀ a u : (X86.State σ),
      (Mem_Fetch (BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 j)) 1#64) 8).run a =
        (.ok modrm.toBitVec, u) → In64BitMode u → DecoderFeatures u → SameControls s u →
        dec.run a = form.run u) :
    (Decode_Legacy_1 (BitVec.add s.RIP (BitVec.ofNat 64 j)) ctx).run
        (afterFetches (beforeFetch s) (j + 1)) =
      some (form.run (afterFetches (beforeFetch s) (j + 3))) := by
  have hf := h.fetchReady
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP bytes := hcode
  obtain ⟨hj0, hop'⟩ := List.getElem?_eq_some_iff.mp hop
  obtain ⟨hj1, hm'⟩ := List.getElem?_eq_some_iff.mp hm
  have f1 := memFetch_run_of_bytesAt (beforeFetch s) (j + 1) hf hc hlow j hj0 (by omega)
  have f2 := memFetch_run_of_bytesAt (beforeFetch s) (j + 2) hf hc hlow (j + 1) hj1 (by omega)
  rw [hop'] at f1
  rw [hm', ← add_ofNat_add] at f2
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hst : SameControls s (afterFetches (beforeFetch s) (j + 3)) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hdisp _ _ f1 (hmode _), hdec _ _ f2 (hmode _) (h.features.of_sameControls hst) hst]

/--
`decodeLegacy1_run_of_modrm_at_controls` for an opcode decoder that may diverge (`PartialSpecM`,
e.g. `0F 70`): its dispatch arm and the form it calls are `PartialSpecM` programs (a total form
appears as `liftTotal`).
-/
theorem decodeLegacy1_run_of_modrm_at_controls_partial [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (bytes : List UInt8) (j : Nat) (op modrm : UInt8)
    (hcode : BytesAt s s.RIP bytes) (hlow : s.RIP.toNat + bytes.length ≤ memoryLimit σ)
    (hop : bytes[j]? = some op) (hm : bytes[j + 1]? = some modrm) (hj : j + 1 < 15)
    (ctx : Instruction_Context) (dec form : X86.Runtime.PartialSpecM X86.Exception (X86.State σ) Unit)
    (hdisp : ∀ a u : (X86.State σ),
      (Mem_Fetch (BitVec.add s.RIP (BitVec.ofNat 64 j)) 8).run a = (.ok op.toBitVec, u) →
      In64BitMode u →
      (Decode_Legacy_1 (BitVec.add s.RIP (BitVec.ofNat 64 j)) ctx).run a = dec.run u)
    (hdec : ∀ a u : (X86.State σ),
      (Mem_Fetch (BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 j)) 1#64) 8).run a =
        (.ok modrm.toBitVec, u) → In64BitMode u → DecoderFeatures u → SameControls s u →
        dec.run a = form.run u) :
    (Decode_Legacy_1 (BitVec.add s.RIP (BitVec.ofNat 64 j)) ctx).run
        (afterFetches (beforeFetch s) (j + 1)) =
      form.run (afterFetches (beforeFetch s) (j + 3)) := by
  have hf := h.fetchReady
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP bytes := hcode
  obtain ⟨hj0, hop'⟩ := List.getElem?_eq_some_iff.mp hop
  obtain ⟨hj1, hm'⟩ := List.getElem?_eq_some_iff.mp hm
  have f1 := memFetch_run_of_bytesAt (beforeFetch s) (j + 1) hf hc hlow j hj0 (by omega)
  have f2 := memFetch_run_of_bytesAt (beforeFetch s) (j + 2) hf hc hlow (j + 1) hj1 (by omega)
  rw [hop'] at f1
  rw [hm', ← add_ofNat_add] at f2
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hst : SameControls s (afterFetches (beforeFetch s) (j + 3)) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hdisp _ _ f1 (hmode _), hdec _ _ f2 (hmode _) (h.features.of_sameControls hst) hst]

/--
`decodeLegacy0_run_of_modrm_at` for an opcode decoder that may diverge (`PartialSpecM`, the x87
opcode `D9`, for its transcendental forms), whose dispatch arm is the decoder itself (`hdisp`, given
the opcode byte).
-/
theorem decodeLegacy0_run_of_modrm_at_partial [Bindings] [MemoryModel σ] (s : X86.State σ) (h : ReadyToStep s)
    (bytes : List UInt8) (j : Nat) (op modrm : UInt8) (hcode : BytesAt s s.RIP bytes)
    (hlow : s.RIP.toNat + bytes.length ≤ memoryLimit σ) (hop : bytes[j]? = some op)
    (hm : bytes[j + 1]? = some modrm) (hj : j + 1 < 15) (ctx : Instruction_Context)
    (dec form : X86.Runtime.PartialSpecM X86.Exception (X86.State σ) Unit)
    (hdisp : ∀ a u : (X86.State σ),
      (Mem_Fetch (BitVec.add s.RIP (BitVec.ofNat 64 j)) 8).run a = (.ok op.toBitVec, u) →
      In64BitMode u →
      (Decode_Legacy_0 (BitVec.add s.RIP (BitVec.ofNat 64 j)) ctx).run a = dec.run u)
    (hdec : ∀ a u : (X86.State σ),
      (Mem_Fetch (BitVec.add (BitVec.add s.RIP (BitVec.ofNat 64 j)) 1#64) 8).run a =
        (.ok modrm.toBitVec, u) → In64BitMode u → DecoderFeatures u → dec.run a = form.run u) :
    (Decode_Legacy_0 (BitVec.add s.RIP (BitVec.ofNat 64 j)) ctx).run
        (afterFetches (beforeFetch s) (j + 1)) =
      form.run (afterFetches (beforeFetch s) (j + 3)) := by
  have hf := h.fetchReady
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP bytes := hcode
  obtain ⟨hj0, hop'⟩ := List.getElem?_eq_some_iff.mp hop
  obtain ⟨hj1, hm'⟩ := List.getElem?_eq_some_iff.mp hm
  have f1 := memFetch_run_of_bytesAt (beforeFetch s) (j + 1) hf hc hlow j hj0 (by omega)
  have f2 := memFetch_run_of_bytesAt (beforeFetch s) (j + 2) hf hc hlow (j + 1) hj1 (by omega)
  rw [hop'] at f1
  rw [hm', ← add_ofNat_add] at f2
  have hmode (k : Nat) : In64BitMode (afterFetches (beforeFetch s) k) :=
    in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have hfeatures : DecoderFeatures (afterFetches (beforeFetch s) (j + 3)) :=
    DecoderFeatures.of_sameControls (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      h.features
  rw [hdisp _ _ f1 (hmode _), hdec _ _ f2 (hmode _) hfeatures]

/-- The opcode of `pre ++ op :: m :: l` is at offset `pre.length`. -/
theorem getElem?_pre_op (pre : List UInt8) (op m : UInt8) (l : List UInt8) :
    (pre ++ op :: m :: l)[pre.length]? = some op := by simp

/-- The ModRM byte of `pre ++ op :: m :: l` is at offset `pre.length + 1`. -/
theorem getElem?_pre_modrm (pre : List UInt8) (op m : UInt8) (l : List UInt8) :
    (pre ++ op :: m :: l)[pre.length + 1]? = some m := by simp

/-- The second opcode byte of `pre ++ 0x0F :: op :: m :: l` is at offset `pre.length + 1`. -/
theorem getElem?_pre_esc_op (pre : List UInt8) (op m : UInt8) (l : List UInt8) :
    (pre ++ 0x0F :: op :: m :: l)[pre.length + 1]? = some op := by
  rw [List.getElem?_append_right (by omega), show pre.length + 1 - pre.length = 0 + 1 by omega]
  rfl

/-- The ModRM byte of `pre ++ 0x0F :: op :: m :: l` is at offset `pre.length + 2`. -/
theorem getElem?_pre_esc_modrm (pre : List UInt8) (op m : UInt8) (l : List UInt8) :
    (pre ++ 0x0F :: op :: m :: l)[pre.length + 1 + 1]? = some m := by
  rw [List.getElem?_append_right (by omega), show pre.length + 1 + 1 - pre.length = 0 + 1 + 1 by
    omega]
  rfl

/-- The bytes after the ModRM byte of `pre ++ op :: m :: l` start at offset `pre.length + 2`. -/
theorem getElem?_pre_tail (pre : List UInt8) (op m : UInt8) (l : List UInt8) (j : Nat) :
    (pre ++ op :: m :: l)[pre.length + 2 + j]? = l[j]? := by
  rw [List.getElem?_append_right (by omega), show pre.length + 2 + j - pre.length = j + 1 + 1 by
    omega]
  rfl

/-- The immediate after the address bytes of `pre ++ op :: m :: (tail ++ immBytes n v)`: byte `j`
of `v` is at offset `pre.length + 2 + tail.length + j`. -/
theorem getElem?_pre_imm {n : Nat} (pre : List UInt8) (op m : UInt8) (tail : List UInt8)
    (v : BitVec n) : ∀ j < n / 8,
      (pre ++ op :: m :: (tail ++ immBytes n v))[pre.length + 2 + tail.length + j]? =
        some (immByte v j) := by
  intro j hj
  have h := immBytes_getElem?_append (pre ++ op :: m :: tail) v j hj
  rw [show (pre ++ op :: m :: tail).length = pre.length + 2 + tail.length by simp; omega,
    List.append_assoc, List.cons_append, List.cons_append] at h
  exact h

end X86Proofs
