import X86Proofs.Lift.Sections
import X86Proofs.VM.Pcrel

set_option autoImplicit false

namespace X86Proofs.VM

open X86 X86.UserProcess X86Proofs.Lift

theorem FuncCode.Placed.relocBytes {fc : FuncCode} {π : Placement} {code : CodeMap}
    (placed : fc.Placed π code) (off index : Nat) (reloc : Reloc) (headBytes : List UInt8)
    (picked : fc.relocs[index]? = some reloc)
    (size : reloc.kind.size = 4) (position : reloc.offset = off+headBytes.length)
    (before : ∀ r ∈ fc.relocs.take index,r.offset+r.kind.size≤off)
    (after_ : ∀ r ∈ fc.relocs.drop (index+1),off+headBytes.length+4≤r.offset)
    (fits : off+headBytes.length+4≤fc.bytes.length)
    (contents : (fc.bytes.drop off).take headBytes.length=headBytes) :
    ∀ b∈codeRange (π.base+BitVec.ofNat 64 off) (headBytes++immBytes 32 (π.rel32 fc index)),b∈code := by
  obtain ⟨valid, nth⟩ := List.getElem?_eq_some_iff.mp picked
  have split : fc.relocs = fc.relocs.take index ++ reloc :: fc.relocs.drop (index+1) := by
    rw [← nth, ← List.drop_eq_getElem_cons valid, List.take_append_drop]
  let a := fc.bytes.take off
  let tail := fc.bytes.drop off
  let n := headBytes.length+4
  let b := tail.take n
  let c := tail.drop n
  have alen : a.length=off := List.length_take_of_le (by omega)
  have blen : b.length=n := List.length_take_of_le (by
    change n≤(fc.bytes.drop off).length
    rw [List.length_drop]
    dsimp [n]
    omega)
  have eq : fc.bytes=a++(b++c) := by rw [List.take_append_drop]; exact (List.take_append_drop off fc.bytes).symm
  have earlier := fillFrom_append_left π 0 (b++c) (rs:=fc.relocs.take index) (a:=a) (by
    simpa only [Nat.sub_zero,alen] using before)
  let a' := fillFrom π 0 (fc.relocs.take index) a
  have alen' : a'.length=off := earlier.2.trans alen
  have relocateField := fillFrom_append_right π 0 a' (rs:=[reloc]) (b:=b++c) (by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    rw [Nat.zero_add,alen',position]
    omega)
  have width : (π.field reloc).length=4 := (length_field π reloc).trans size
  have relative : reloc.offset-off=headBytes.length := by omega
  have patched : patchBytes b headBytes.length (π.field reloc) = headBytes ++ π.field reloc := by
    have bits : b.take headBytes.length=headBytes := by
      change ((fc.bytes.drop off).take n).take headBytes.length=headBytes
      rw [List.take_take,Nat.min_eq_left (by dsimp [n]; omega)]
      exact contents
    rw [patchBytes,bits,List.drop_of_length_le (by simp only [blen,width,n,Nat.le_refl]),List.append_nil]
  have field : π.field reloc=immBytes 32 (π.rel32 fc index) := by
    rw [Placement.field_eq_immBytes π size,Placement.rel32,List.getD_eq_getElem?_getD,picked,Option.getD_some]
  have sectionLen : (a'++(headBytes++π.field reloc)).length=off+n := by
    rw [List.length_append,List.length_append,alen',width]
  have rest := fillFrom_append_right π 0 (a'++(headBytes++π.field reloc)) (rs:=fc.relocs.drop (index+1)) (b:=c) (by
    simpa only [Nat.zero_add,sectionLen,Nat.add_assoc] using after_)
  apply placed.bytes_at (off:=off)
  have intermediate :
      fillFrom π 0 [reloc] (a'++(b++c)) = (a'++(headBytes++π.field reloc))++c := by
    rw [relocateField,Nat.zero_add,alen']
    change a'++patchBytes (b++c) (reloc.offset-off) (π.field reloc)=_
    rw [relative,patchBytes_append_left (show headBytes.length + (π.field reloc).length ≤ b.length by rw [width,blen]; exact Nat.le_refl _),patched]
    simp only [List.append_assoc]
  have linked : fc.fill π=(a'++(headBytes++π.field reloc))++fillFrom π (off+n) (fc.relocs.drop (index+1)) c := by
    rw [fill_eq_fillFrom]
    conv => lhs; rw [split, fillFrom_append_relocs, eq, earlier.1]
    change fillFrom π 0 ([reloc]++fc.relocs.drop (index+1)) (a'++(b++c))=_
    rw [fillFrom_append_relocs,intermediate,rest,Nat.zero_add,sectionLen]
  have dropA : a'.drop off=[] := List.drop_of_length_le (by simp only [alen',Nat.le_refl])
  rw [linked,List.append_assoc,List.drop_append_of_le_length (by simp only [alen',Nat.le_refl]),
    dropA,List.nil_append,← field,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
end X86Proofs.VM
