import X86Proofs.Instructions.X87Binary64.Effect

namespace X86Proofs

open X86 X86.Machine X86.UserProcess X86.Helpers

set_option maxRecDepth 1500
set_option maxHeartbeats 120000

variable {σ : Type} [PhysicalMemory σ]
variable [Bindings] [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
  [MemoryModel σ] [DataModel σ]

omit [DataModel σ] in
theorem fld64After_holds (s : X86.State σ) (h : ReadyToStep s) (len : Nat) (am : AddrMode)
    (hcs : s.CS.selector = 0x33) :
    (fld64Effect s.RIP len am s).Holds s (fld64After s len am) := by
  refine ⟨?_, ?_, trivial, ?_⟩
  · change (if !false && !s.Repeat_String_Operation && !s.«MSRLIST::In_Process» then _ else _) = _
    rw [h.ready.repeatClear, h.ready.msr]
    rfl
  · rw [Write.allHold_iff]
    intro w hw
    simp only [fld64Effect, x87MemWrites, List.mem_append, List.mem_map, List.mem_cons,
      List.mem_nil_iff, or_false, x87Top_eq] at hw
    rcases hw with ⟨r, _, rfl⟩ | rfl | rfl | rfl | rfl
    · change (fprSet s.FP87 _ _)[fprIndex r] = _
      dsimp only
      split
      next heq => subst r; exact fprSet_get_self _ _ _
      next hne => exact fprSet_get_of_ne _ (Ne.symm hne) _
    · rfl
    · change fswRest (fswSetTop (fldConvStatus _ _ _) _) = _
      rw [fswRest_fswSetTop, fswRest_fldConvStatus]; rfl
    · change fswCC (fswSetTop (fldConvStatus _ _ _) _) &&& 2 = _
      rw [fswCC_fswSetTop]; exact fswCC_fldConvStatus_c1 _ _ _
    · exact (show x87Binary64Ptr (x87ModRM am 0) s.RIP (am.addrAt s len) s.CS.selector =
          x87Binary64Ptr (x87ModRM am 0) s.RIP (am.addrAt s len) from
        congrArg (fun cs => x87Binary64Ptr (x87ModRM am 0) s.RIP (am.addrAt s len) cs) hcs)
  · rw [fld64Effect_components]
    refine ⟨fun c hc hm => ?_, fun _ _ => rfl, ?_, MemoryLayout.grows_refl _⟩
    · cases c with
      | fpr r => exact (hc (List.mem_append_left _ (List.mem_map_of_mem (mem_x87Slots r)))).elim
      | rip | ftw | fsw | fcc | fpuPtr => exact (hc (by simp)).elim
      | xmm r => exact Component.agrees_xmm_of_zmm rfl r
      | mem _ _ => exact absurd hm (by simp [Component.isMem])
      | _ => rfl
    · rfl

theorem fstp64After_holds (s : X86.State σ) (h : ReadyToStep s) (len : Nat) (am : AddrMode)
    (hcs : s.CS.selector = 0x33) (hw : DataWritable s (am.addrAt s len) 8) :
    (fstp64Effect s.RIP len am s).Holds s (fstp64After s len am) := by
  let a := am.addrAt s len
  let v := x87ToFloat 64 s.FP87_Control s.FP87[fprIndex (fswTop s.FP87_Status)]
  have hext : (fstp64After s len am).external = memStore s.external a v.1 := rfl
  refine ⟨?_, ?_, trivial, ?_⟩
  · change (if !false && !s.Repeat_String_Operation && !s.«MSRLIST::In_Process» then _ else _) = _
    rw [h.ready.repeatClear, h.ready.msr]
    rfl
  · simp only [fstp64Effect, x87MemWrites, Write.AllHold, x87Top_eq, fstp64Value_eq]
    refine ⟨?_, rfl, ?_, ?_, ?_⟩
    · change memLoad (memStore s.external a v.1) a 64 = v.1
      exact memLoad_memStore_of_accessible _ _ (by decide) (by decide) v.1 hw.mem hw.low
    · change fswRest (fswSetTop (x87StoreStatus _ _ _ _) _) = _
      rw [fswRest_fswSetTop, fswRest_x87StoreStatus]; rfl
    · change fswCC (fswSetTop (x87StoreStatus _ _ _ _) _) &&& 2 = _
      rw [fswCC_fswSetTop]; exact fswCC_x87StoreStatus _ _ _ _
    · exact (show x87Binary64Ptr (x87ModRM am 3) s.RIP (am.addrAt s len) s.CS.selector =
          x87Binary64Ptr (x87ModRM am 3) s.RIP (am.addrAt s len) from
        congrArg (fun cs => x87Binary64Ptr (x87ModRM am 3) s.RIP (am.addrAt s len) cs) hcs)
  · rw [fstp64Effect_components]
    refine ⟨fun c hc hm => ?_, fun cell hcell => ?_, ?_, ?_⟩
    · cases c with
      | fpr r => exact Component.agrees_fpr_of_fp87 rfl r
      | rip | ftw | fsw | fcc | fpuPtr => exact (hc (by simp)).elim
      | xmm r => exact Component.agrees_xmm_of_zmm rfl r
      | mem _ _ => exact absurd hm (by simp [Component.isMem])
      | _ => rfl
    · rw [hext]
      exact memStore_cellByte _ _ _ cell (hcell _ List.mem_cons_self)
    · rfl
    · rw [hext]; exact memStore_grows _ _ _

end X86Proofs
