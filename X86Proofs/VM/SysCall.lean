import X86Proofs.VM.Instrs

/-!
# A block that is one `syscall`, from the certificate

At a `syscall`'s entry, the per-instruction certificate checks only that the call's first argument
is the value its instruction's map names for RAX (`Target.kernelEnd`, `ThreadAt.kernel_sys_rax`).
It does not check the six argument registers (RDI, RSI, RDX, R10, R8, R9): the IR passes them as
the call's arguments, but nothing ties those values to the registers. They are tied for a block
that is the `syscall` alone (as a lifted function's blocks are cut: a `syscall` that is not a
`sigreturn` starts a block) and passes each of its arguments in place (`Func.SysBlock`): the thread
is then at the block's entry, whose register map names each register live there as its own argument
(`BlockInstrs.entry`), so each argument register live at the block is the call's argument there.

- `Body.sysArgs`: the positions a block's `syscall` passes as its arguments.
- `Func.SysBlock F site`: block `site` of `F` is one instruction, a `syscall` passing its arguments
  in place (decided on a lifted function by `rfl` and `decide`).
- `ThreadAt.index_eq_zero`: a thread at its boundary in a one-instruction block is at its entry;
  `ThreadAt.callsSys_body`: in a block that ends in a `syscall`, what is left of it does.
- `ThreadAt.kernel_sys_code`: at a block that ends in a `syscall` (`Body.callsSys`), the code holds
  `syscall`'s bytes (`0F 05`) at RIP: the certificate's kernel instruction there is a `.sys`.
- `ThreadAt.kernel_sys_args`: at a `Func.SysBlock`, each register live at the block (`Live`) is the
  call's argument at its position.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

variable {σ : Type}

/-- The positions in scope a block's terminator passes to a `syscall` as its arguments: `some` for
a block that is a bare call of `.sys`, `none` otherwise. -/
def Body.sysArgs {n : Nat} : Body σ n → Option (List Nat)
  | .terminate (.call ⟨.sys, a⟩ _) => some (a.toList.map Fin.val)
  | _ => none

/-- A block whose terminator passes arguments to a `syscall` ends in one. -/
theorem Body.callsSys_of_sysArgs {n : Nat} {body : Body σ n} {ps : List Nat}
    (h : Body.sysArgs body = some ps) : Body.callsSys body = true := by
  match body, h with
  | .terminate (.call ⟨.sys, _⟩ _), _ => rfl

/-- Block `site` of `F` is one instruction, a `syscall` that passes each of the block's arguments in
place (argument `i` is the block's argument `i`): how a lifted function holds a `syscall` that is
not a `sigreturn`. -/
def Func.SysBlock (F : Func σ) (site : Nat) : Prop :=
  (F.counts site).length = 1 ∧
    ∃ body, F.blocks site = some body ∧ Body.sysArgs body = some (List.range Reg.count)

/-- A one-`syscall` block ends in a `syscall`. -/
theorem Func.SysBlock.callsSys {F : Func σ} {site : Nat} (h : F.SysBlock site) :
    ∃ body, F.blocks site = some body ∧ Body.callsSys body = true := by
  obtain ⟨-, body, hb, hargs⟩ := h
  exact ⟨body, hb, Body.callsSys_of_sysArgs hargs⟩

/-- A kernel instruction's target that a body ending in a `syscall` checks is `.sys`. -/
theorem Target.eq_sys_of_kernelEnd {target : Target} {n : Nat} {map : RegMap} {body : Body σ n}
    (h : target.kernelEnd map body = true) (hsys : Body.callsSys body = true) : target = .sys := by
  cases body with
  | letOp => cases target <;> simp [Target.kernelEnd] at h
  | terminate t =>
    cases t with
    | call e cont =>
      obtain ⟨label, a⟩ := e
      cases label <;> cases target <;> simp_all [Target.kernelEnd, Body.callsSys]
    | br e =>
      obtain ⟨label, a⟩ := e
      cases label <;> cases target <;> simp [Target.kernelEnd, Body.callsSys] at h hsys
    | condBr c e₁ e₂ => cases target <;> simp [Target.kernelEnd] at h
    | switchBr i cases | switchCall i cases _ => cases target <;> simp [Target.kernelEnd] at h
    | switch value cases => cases target <;> simp [Target.kernelEnd] at h
    | ret o tag => cases target <;> simp [Target.kernelEnd] at h

section Step

variable [PhysicalMemory σ] [MemoryLayout σ] [WriteGuard σ] {M : InstrMachine σ} {img : Image σ}
  {G : Image.Instrs M img} {base : Nat}

/-- A thread at its boundary in a block of one instruction is at the block's entry: the
instructions left in its block are never none (`InstrsOn.counts_ne_nil`). -/
theorem ThreadAt.index_eq_zero {t : Thread σ} {s : X86.State σ} (h : ThreadAt G base t s)
    {F : Func σ} (hF : img.func t.fn = some F) (hone : (F.counts t.label).length = 1) :
    t.index = 0 := by
  obtain ⟨e, he, -, is, -, -, -, hcounts, -⟩ := h
  rw [Image.func_of_entry he, Option.some.injEq] at hF
  subst hF
  have hlen := congrArg List.length hcounts
  rw [List.length_drop, hone] at hlen
  have hpos : 0 < is.counts.length := List.length_pos_iff.mpr is.counts_ne_nil
  omega

/-- A thread at its boundary in a block that ends in a `syscall` has what is left of the block end
in it: the certificate's instructions are the block's (`BlockInstrs.block`), and the ones left end
as all of them do (`InstrsOn.callsSys_drop`). -/
theorem ThreadAt.callsSys_body {t : Thread σ} {s : X86.State σ} (h : ThreadAt G base t s)
    {F : Func σ} {body : Body σ} (hF : img.func t.fn = some F) (hb : F.blocks t.label = some body)
    (hsys : Body.callsSys body = true) : Body.callsSys t.cursor.body = true := by
  obtain ⟨e, he, -, is, -, hdrop, hbody, -⟩ := h
  rw [Image.func_of_entry he, Option.some.injEq] at hF
  subst hF
  have hblock := ((G.fn t.fn e he).block t.label body hb).block
  have := congrArg (fun p : Σ n, InstrsOn σ Target Target.sig n => Body.callsSys p.2.block) hdrop
  simp only at this
  rw [hbody, ← this, InstrsOn.callsSys_drop, hblock]
  exact hsys

/-- **`syscall`'s bytes at a `syscall`, certified.** A thread at its boundary whose instruction step
enters the kernel at the end of a block that ends in a `syscall` (`Body.callsSys` of what is left of
its body) is at `syscall`'s bytes, `0F 05`, in the image's code: the certificate's kernel
instruction there checks a `.sys` target (`Target.kernelEnd`, `Target.eq_sys_of_kernelEnd`), whose
bytes are `syscall`'s (`Target.kernelBytes`). -/
theorem ThreadAt.kernel_sys_code {t : Thread σ} {s : X86.State σ} (h : ThreadAt G base t s)
    {args : CFG.Values Value Reg.count} {m : σ} {r : Resume σ}
    (hk : t.step img = .kernel args m r) (hsys : Body.callsSys t.cursor.body = true) :
    ∀ x ∈ codeRange s.RIP [0x0F, 0x05], x ∈ img.code := by
  obtain ⟨e, he, -, is, blockCode, -, hbody, hcounts, hlock, hrip, -, hbytes, hblock, -⟩ := h
  obtain ⟨fn, label, index, ⟨scope, body, store⟩, stack⟩ := t
  have hF : img.func fn = some e.func := Image.func_of_entry he
  dsimp only at hbody hcounts hlock hsys
  cases hlock with
  | @last _ map address bytes left tail last nonempty user =>
    simp only [InstrsOn.block] at hbody
    subst body
    have hlast : ¬ index + 1 < (e.func.counts label).length := by
      have hlen := congrArg List.length hcounts
      simp only [List.length_drop, InstrsOn.counts, List.length_cons, List.length_nil] at hlen
      omega
    rw [Thread.step_last (t := ⟨fn, label, index, ⟨scope, tail, store⟩, stack⟩) hF hlast] at hk
    change Thread.transfer img fn label stack (tail.eval (dialect img.code) scope store) =
      .kernel args m r at hk
    have := kernelTransfer_eval_of_userEnd user img.code scope store
    rw [Thread.kernelTransfer_of_transfer hk] at this
    exact nomatch this
  | @kernel _ map address bytes left tail target hend hbytes' =>
    simp only [InstrsOn.block] at hbody
    subst body
    obtain rfl := Target.eq_sys_of_kernelEnd hend hsys
    obtain rfl : bytes = [0x0F, 0x05] := by simpa [Target.kernelBytes] using hbytes'
    intro x hx
    refine hblock x (hbytes x ?_)
    rw [← hrip]
    exact hx
  | @cons _ m' map address bytes ops rest step nonempty lockstep =>
    simp only [InstrsOn.block] at hbody
    subst body
    have hlen := congrArg List.length hcounts
    simp only [List.length_drop, InstrsOn.counts, List.length_cons] at hlen
    have hpos : 0 < rest.counts.length := List.length_pos_iff.mpr rest.counts_ne_nil
    have hlt : index + 1 < (e.func.counts label).length := by omega
    rw [Thread.step_inside (t := ⟨fn, label, index, ⟨scope, ops.append rest.block, store⟩, stack⟩)
      hF hlt] at hk
    split at hk <;> exact nomatch hk

/-- **The arguments at a one-`syscall` block, certified.** A thread at its boundary whose
instruction step enters the kernel at a block of one instruction, a `syscall` that passes its
arguments in place (`Func.SysBlock`), passes each register live at the block (`Live`) as the
call's argument at its position: the thread is at the block's entry (`ThreadAt.index_eq_zero`),
where the certificate's register map names each register live there as its own argument
(`BlockInstrs.entry`), and at the boundary each register the map names is the state's (`At`). -/
theorem ThreadAt.kernel_sys_args {t : Thread σ} {s : X86.State σ} (h : ThreadAt G base t s)
    {args : CFG.Values Value Reg.count} {m : σ} {r : Resume σ}
    (hk : t.step img = .kernel args m r) {F : Func σ} (hF : img.func t.fn = some F)
    (hsite : F.SysBlock t.label) {i : Nat} (hi : i < Reg.count) (hlive : Live (F.live t.label) i) :
    args[i] = (Reg.ofIndex i).read s := by
  obtain ⟨hone, body₀, hb₀, hargs⟩ := hsite
  have hindex := h.index_eq_zero hF hone
  obtain ⟨e, he, -, is, blockCode, hdrop, hbody, hcounts, hlock, -, hat, -, -, -⟩ := h
  rw [Image.func_of_entry he, Option.some.injEq] at hF
  subst hF
  have hbi := (G.fn t.fn e he).block t.label body₀ hb₀
  rw [hindex, InstrsOn.drop_zero] at hdrop
  have hmap : is.map = entryMap (e.func.live t.label) := by
    rw [← hbi.entry]
    exact (congrArg (fun p : Σ n, InstrsOn σ Target Target.sig n => p.2.map) hdrop).symm
  have hsa : Body.sysArgs is.block = some (List.range Reg.count) := by
    rw [← hargs, ← hbi.block]
    exact (congrArg (fun p : Σ n, InstrsOn σ Target Target.sig n => Body.sysArgs p.2.block)
      hdrop).symm
  obtain ⟨fn, label, index, ⟨scope, body, store⟩, stack⟩ := t
  have hF : img.func fn = some e.func := Image.func_of_entry he
  dsimp only at hbody hcounts hlock hat hmap hsa hindex
  subst hindex
  cases hlock with
  | @last _ map address bytes left tail last nonempty user =>
    simp only [InstrsOn.block] at hbody
    subst body
    have hlast : ¬ 0 + 1 < (e.func.counts label).length := by
      have hlen := congrArg List.length hcounts
      simp only [List.length_drop, InstrsOn.counts, List.length_cons, List.length_nil] at hlen
      omega
    rw [Thread.step_last (t := ⟨fn, label, 0, ⟨scope, tail, store⟩, stack⟩) hF hlast] at hk
    change Thread.transfer img fn label stack (tail.eval (dialect img.code) scope store) =
      .kernel args m r at hk
    have := kernelTransfer_eval_of_userEnd user img.code scope store
    rw [Thread.kernelTransfer_of_transfer hk] at this
    exact nomatch this
  | @kernel _ map address bytes left tail target hend hbytes' =>
    simp only [InstrsOn.block] at hbody hsa
    simp only [InstrsOn.map] at hat hmap
    subst body hmap
    have hlast : ¬ 0 + 1 < (e.func.counts label).length := by
      have hlen := congrArg List.length hcounts
      simp only [List.length_drop, InstrsOn.counts, List.length_cons, List.length_nil] at hlen
      omega
    rw [Thread.step_last (t := ⟨fn, label, 0, ⟨scope, tail, store⟩, stack⟩) hF hlast] at hk
    change Thread.transfer img fn label stack (tail.eval (dialect img.code) scope store) =
      .kernel args m r at hk
    obtain ⟨a, cont, rfl, -⟩ := Target.kernelEnd_callsSys hend (Body.callsSys_of_sysArgs hsa)
    change Thread.transfer img fn label stack
      (.call ⟨.sys, scope.select a, store⟩ (cont.eval scope)) = .kernel args m r at hk
    have hai : (a[i]'hi).val = i := by
      simp only [Body.sysArgs, Option.some.injEq] at hsa
      have := congrArg (·[i]?) hsa
      simp only [List.getElem?_map, Vector.getElem?_toList, List.getElem?_range hi] at this
      simpa [hi] using this
    by_cases hc : ∃ k, (cont.eval scope).target = .local k
    · obtain ⟨k, hc⟩ := hc
      rw [Thread.transfer_call_sys_of img fn label stack _ store hc] at hk
      cases hk
      have hmem : (i, i) ∈ entryMap (e.func.live label) :=
        List.mem_append_left _ (List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, by simp only [hlive, ↓reduceIte]⟩)
      obtain ⟨hin, hv⟩ := hat i i hmem
      simp only [Values.getElem_select, Fin.getElem_fin, hai]
      exact (Reg.slotMatches_of_lt hi).mp hv
    · rw [Thread.transfer_call_nonlocal img fn label stack _ _ fun k h => hc ⟨k, h⟩] at hk
      exact nomatch hk
  | @cons _ m' map address bytes ops rest step nonempty lockstep =>
    simp only [InstrsOn.block] at hbody
    subst body
    have hlen := congrArg List.length hcounts
    simp only [List.length_drop, InstrsOn.counts, List.length_cons] at hlen
    have hpos : 0 < rest.counts.length := List.length_pos_iff.mpr rest.counts_ne_nil
    have hlt : 0 + 1 < (e.func.counts label).length := by omega
    rw [Thread.step_inside (t := ⟨fn, label, 0, ⟨scope, ops.append rest.block, store⟩, stack⟩)
      hF hlt] at hk
    split at hk <;> exact nomatch hk

end Step

end X86Proofs.VM
