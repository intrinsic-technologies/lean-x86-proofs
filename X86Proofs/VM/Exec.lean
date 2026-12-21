import X86Proofs.VM.Bare

/-!
# Executions of a thread

- **Executions.** `Thread.Exec img t o`: from `t`, finitely many block steps (`Thread.blockStep`),
  never stuck, then a return with no frame left, with output `o` (the outermost return). It is
  inductive, so a proof of one is a proof of safety and termination however deep the recursion;
  it is the execution of the level `Thread.sem img` (`Thread.exec_iff_sem`).
- **Splicing.** A thread's frames below the top are never read by its steps: a call pushes on top
  and a return pops the top. So a callee's execution with no frame runs the same under any frames
  `s`, up to its return into them (`Thread.Exec.splice`: it reaches a thread whose block step is
  `Thread.ret img s o`). That is what makes a callee's contract usable inside its caller
  (`Satisfies.call`, `VM/Contract.lean`).
- **Through the kernel.** `Thread.ExecK img K t P`: every run from `t` returns from its outermost
  frame with an output satisfying `P`, where at a `kernel args m r` outcome the run goes on as
  every thread `t'` with `K args m r t'`, and there is at least one. `K` is what the kernel may do
  (on the bare machine nothing: `Thread.ExecK.exec_of_empty`).
- **Instructions and blocks.** From any thread, the instructions left in its block run to a thread
  whose instruction step is the block's step (`Thread.instr_block`). So the instruction level
  implements the block level with the identity relation (`Thread.instr_simulates`), and the block
  level implements the instruction level with a thread inside the block of another
  (`Thread.Inside`: the same function, block and stack, and the rest of the body goes where the
  other's does; `Thread.block_simulates`). From a block's entry the two levels have the same
  executions (`Thread.Exec.instr`, `Thread.Exec.of_instr`), whatever the instruction counts: wrong
  counts cost a later proof, never soundness. These are the thread forms of
  `Program.instrSem_simulates` and `Program.sem_simulates_instr` (`CFG/Instruction.lean`).
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

variable {σ : Type} [PhysicalMemory σ] [WriteGuard σ]

/-- From `t`, finitely many block steps, never stuck, then a return with no frame left with
output `o`. -/
inductive Thread.Exec (img : Image σ) : Thread σ → CFG.Output Value σ Reg.count → Prop where
  /-- The block returns with no frame left. -/
  | done {t : Thread σ} {o : CFG.Output Value σ Reg.count} (h : t.blockStep img = .done o) :
      Thread.Exec img t o
  /-- The block goes on to `u`, and the thread returns from there. -/
  | next {t u : Thread σ} {o : CFG.Output Value σ Reg.count} (h : t.blockStep img = .next u)
      (tail : Thread.Exec img u o) : Thread.Exec img t o

variable {img : Image σ} {t u : Thread σ} {o : CFG.Output Value σ Reg.count}

/-- An execution is an execution of the threads' level. -/
theorem Thread.Exec.sem (h : Thread.Exec img t o) : (Thread.sem img).Exec t o := by
  induction h with
  | done h => exact .ret h
  | next h _ ih => exact .step h ih

/-- An execution of the threads' level is an execution. -/
theorem Thread.Exec.of_sem {t : (Thread.sem img).State} {o : (Thread.sem img).Output}
    (h : (Thread.sem img).Exec t o) : Thread.Exec img t o := by
  induction h with
  | ret h => exact .done h
  | step h _ ih => exact .next h ih

/-- A thread's execution is its execution as a level. -/
theorem Thread.exec_iff_sem : Thread.Exec img t o ↔ (Thread.sem img).Exec t o :=
  ⟨Thread.Exec.sem, Thread.Exec.of_sem⟩

/-- Block steps, then an execution: an execution. -/
theorem Thread.Reaches.exec (h : Thread.Reaches img t u) (he : Thread.Exec img u o) :
    Thread.Exec img t o :=
  Thread.Exec.of_sem (Semantics.Reaches.exec h he.sem)

/-! ## Splicing a callee's execution under frames -/

/-- An execution under more frames `s`: the thread reaches one whose block step returns its
output into `s`. -/
theorem Thread.Exec.append (h : Thread.Exec img t o) (s : List (Frame σ)) :
    ∃ u, Thread.Reaches img (t.withStack (t.stack ++ s)) u ∧
      u.blockStep img = Thread.ret img s o := by
  induction h with
  | @done t o h =>
    obtain ⟨hs, hret⟩ := Thread.blockStep_eq_done h
    refine ⟨t.withStack s, ?_, hret s⟩
    rw [hs, List.nil_append]
    exact .refl _
  | @next t u o h _ ih =>
    obtain ⟨w, hw, hret⟩ := ih
    exact ⟨w, .step (Thread.blockStep_append_next h s) hw, hret⟩

/-- A callee's execution with no frame runs the same under any frames `s`, up to its return into
them: from the callee under `s`, the thread reaches one whose block step is the return of the
callee's output `o` into `s` (`Thread.ret img s o`: into a call frame on top, the caller's
continuation if the frame's guard accepts the tag). -/
theorem Thread.Exec.splice (h : Thread.Exec img t o) (hs : t.stack = []) (s : List (Frame σ)) :
    ∃ u, Thread.Reaches img (t.withStack s) u ∧ u.blockStep img = Thread.ret img s o := by
  have := h.append s
  rwa [hs, List.nil_append] at this

/-- A callee's execution with no frame, under frames `s` into which its return goes on as `t'`:
the thread under `s` reaches `t'`. -/
theorem Thread.Exec.splice_next {s : List (Frame σ)} {t' : Thread σ} (h : Thread.Exec img t o)
    (hs : t.stack = []) (hret : Thread.ret img s o = .next t') :
    Thread.Reaches img (t.withStack s) t' := by
  obtain ⟨u, hu, hstep⟩ := h.splice hs s
  exact hu.tail (hstep.trans hret)

/-- A callee's execution with no frame, under frames `s` into which its return goes on as `t'`,
from which the thread returns with `o'`: the thread under `s` returns with `o'`. -/
theorem Thread.Exec.splice_exec {s : List (Frame σ)} {t' : Thread σ}
    {o' : CFG.Output Value σ Reg.count} (h : Thread.Exec img t o) (hs : t.stack = [])
    (hret : Thread.ret img s o = .next t') (he : Thread.Exec img t' o') :
    Thread.Exec img (t.withStack s) o' :=
  (h.splice_next hs hret).exec he

/-! ## Executions through the kernel -/

/-- Every run from `t` returns from its outermost frame with an output satisfying `P`: at a
`kernel args m r` outcome it goes on as every thread `t'` with `K args m r t'` (what the kernel may
do), and there is at least one. -/
inductive Thread.ExecK (img : Image σ)
    (K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop) :
    Thread σ → (CFG.Output Value σ Reg.count → Prop) → Prop where
  /-- The block returns with no frame left, with an output satisfying `P`. -/
  | done {t : Thread σ} {P : CFG.Output Value σ Reg.count → Prop} {o : CFG.Output Value σ Reg.count}
      (h : t.blockStep img = .done o) (hP : P o) : Thread.ExecK img K t P
  /-- The block goes on to `u`, and every run from there returns satisfying `P`. -/
  | next {t u : Thread σ} {P : CFG.Output Value σ Reg.count → Prop}
      (h : t.blockStep img = .next u) (tail : Thread.ExecK img K u P) : Thread.ExecK img K t P
  /-- The block enters the kernel, which may go on as some thread, and from every thread it may go
  on as every run returns satisfying `P`. -/
  | kernel {t : Thread σ} {P : CFG.Output Value σ Reg.count → Prop}
      {args : CFG.Values Value Reg.count} {m : σ} {r : Resume σ}
      (h : t.blockStep img = .kernel args m r) (hK : ∃ t', K args m r t')
      (tail : ∀ t', K args m r t' → Thread.ExecK img K t' P) : Thread.ExecK img K t P

variable {K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop}
  {P Q : CFG.Output Value σ Reg.count → Prop}

/-- An execution whose output satisfies `P` is one through any kernel. -/
theorem Thread.Exec.execK (h : Thread.Exec img t o) (hP : P o) : Thread.ExecK img K t P := by
  induction h with
  | done h => exact .done h hP
  | next h _ ih => exact .next h (ih hP)

/-- A weaker output condition. -/
theorem Thread.ExecK.mono (h : Thread.ExecK img K t P) (hPQ : ∀ o, P o → Q o) :
    Thread.ExecK img K t Q := by
  induction h with
  | done h hP => exact .done h (hPQ _ hP)
  | next h _ ih => exact .next h (ih hPQ)
  | kernel h hK _ ih => exact .kernel h hK fun t' ht' => ih t' ht' hPQ

/-- Block steps, then an execution through the kernel: an execution through the kernel. -/
theorem Thread.Reaches.execK (h : Thread.Reaches img t u) (he : Thread.ExecK img K u P) :
    Thread.ExecK img K t P := by
  induction h with
  | refl => exact he
  | step hs _ ih => exact .next hs (ih he)

/-- Through a kernel that never lets a thread go on (the bare machine's), an execution through the
kernel is an execution. -/
theorem Thread.ExecK.exec_of_empty (hK : ∀ args m r t', ¬ K args m r t')
    (h : Thread.ExecK img K t P) : ∃ o, Thread.Exec img t o ∧ P o := by
  induction h with
  | done h hP => exact ⟨_, .done h, hP⟩
  | next h _ ih =>
    obtain ⟨o, he, hP⟩ := ih
    exact ⟨o, .next h he, hP⟩
  | kernel _ hex _ _ =>
    obtain ⟨t', ht'⟩ := hex
    exact absurd ht' (hK _ _ _ _)

/-! ## Instructions and blocks -/

/-- From any thread, the instructions left in its block run to a thread whose instruction step is
the thread's block step: the block's transfer (going on, a return, the kernel) or stuck. -/
theorem Thread.instr_block (t : Thread σ) :
    ∃ t', Thread.InstrReaches img t t' ∧ t'.step img = t.blockStep img := by
  cases hF : img.func t.fn with
  | none =>
    exact ⟨t, .refl t, by rw [Thread.step_of_func_none hF, Thread.blockStep_of_func_none hF]⟩
  | some F =>
    generalize hm : (F.counts t.label).length - t.index = m
    induction m generalizing t with
    | zero =>
      have hlt : ¬ t.index + 1 < (F.counts t.label).length := by omega
      exact ⟨t, .refl t, by rw [Thread.step_last hF hlt, Thread.blockStep_of_func hF]⟩
    | succ m ih =>
      by_cases hlt : t.index + 1 < (F.counts t.label).length
      · have hstep := Thread.step_inside hF hlt
        cases hadv : t.cursor.advance (dialect img.code) (F.counts t.label)[t.index] with
        | none =>
          refine ⟨t, .refl t, ?_⟩
          rw [hstep, hadv, Thread.blockStep_of_func hF, Cursor.finish_of_advance_none hadv]
          rfl
        | some c =>
          rw [hadv] at hstep
          obtain ⟨t', hr, ht'⟩ :=
            ih (t := { t with index := t.index + 1, cursor := c }) hF
              (by show (F.counts t.label).length - (t.index + 1) = m; omega)
          refine ⟨t', .step hstep hr, ?_⟩
          rw [ht', Thread.blockStep_of_func (t := { t with index := t.index + 1, cursor := c }) hF,
            Thread.blockStep_of_func hF]
          show Thread.transfer img t.fn t.label t.stack (c.finish (dialect img.code)) = _
          rw [Cursor.finish_of_advance hadv]
      · exact ⟨t, .refl t, by rw [Thread.step_last hF hlt, Thread.blockStep_of_func hF]⟩

/-- The instruction level implements the block level: a block step is its instructions' steps in
order, and a block that returns with no frame left is its instructions' execution with that
output. -/
theorem Thread.instr_simulates (img : Image σ) :
    Simulation (Thread.instrSem img) (Thread.sem img) Eq Eq where
  step := by
    rintro x y a rfl hstep
    obtain ⟨t', hr, ht'⟩ := Thread.instr_block (img := img) x
    exact ⟨y, hr.tail (ht'.trans hstep), rfl⟩
  ret := by
    rintro x o a rfl hret
    obtain ⟨t', hr, ht'⟩ := Thread.instr_block (img := img) x
    exact ⟨o, hr.exec (.ret (ht'.trans hret)), rfl⟩

/-- Thread `x` is inside the block of thread `a`: the same function, block and stack, and the rest
of `x`'s body goes where the rest of `a`'s does (as after some of `a`'s instructions). -/
def Thread.Inside (img : Image σ) (x a : Thread σ) : Prop :=
  x.fn = a.fn ∧ x.label = a.label ∧ x.stack = a.stack ∧
    x.cursor.finish (dialect img.code) = a.cursor.finish (dialect img.code)

/-- A thread is inside its own block. -/
theorem Thread.Inside.refl (t : Thread σ) : Thread.Inside img t t := ⟨rfl, rfl, rfl, rfl⟩

/-- A thread inside another's block has the same block step. -/
theorem Thread.Inside.blockStep {x a : Thread σ} (h : Thread.Inside img x a) :
    x.blockStep img = a.blockStep img := by
  obtain ⟨hfn, hlabel, hstack, hfinish⟩ := h
  simp only [Thread.blockStep, hfn, hlabel, hstack, hfinish]

/-- The block level implements the instruction level: an instruction before its block's last is
matched by no block step, the thread staying inside the block (`Thread.Inside`), and a block's last
instruction by the block's step. -/
theorem Thread.block_simulates (img : Image σ) :
    Simulation (Thread.sem img) (Thread.instrSem img) (Thread.Inside img) Eq where
  step := by
    intro x y a hin hstep
    replace hstep : x.step img = .next y := hstep
    obtain ⟨F, hF⟩ := Thread.step_func hstep (by simp)
    by_cases hlt : x.index + 1 < (F.counts x.label).length
    · rw [Thread.step_inside hF hlt] at hstep
      split at hstep
      · rename_i c hc
        obtain rfl := Thread.Outcome.next.inj hstep
        exact ⟨a, .refl a, hin.1, hin.2.1, hin.2.2.1, (Cursor.finish_of_advance hc).trans hin.2.2.2⟩
      · exact nomatch hstep
    · rw [Thread.step_last hF hlt, ← Thread.blockStep_of_func hF, hin.blockStep] at hstep
      exact ⟨y, .single hstep, Thread.Inside.refl y⟩
  ret := by
    intro x o a hin hret
    replace hret : x.step img = .done o := hret
    obtain ⟨F, hF⟩ := Thread.step_func hret (by simp)
    by_cases hlt : x.index + 1 < (F.counts x.label).length
    · rw [Thread.step_inside hF hlt] at hret
      split at hret <;> exact nomatch hret
    · rw [Thread.step_last hF hlt, ← Thread.blockStep_of_func hF, hin.blockStep] at hret
      exact ⟨o, .ret hret, rfl⟩

/-- An execution by blocks is an execution by instructions, with the same output. -/
theorem Thread.Exec.instr (h : Thread.Exec img t o) : (Thread.instrSem img).Exec t o := by
  obtain ⟨o', he, rfl⟩ := (Thread.instr_simulates img).exec h.sem rfl
  exact he

/-- An execution by instructions is an execution by blocks, with the same output. -/
theorem Thread.Exec.of_instr (h : (Thread.instrSem img).Exec t o) : Thread.Exec img t o := by
  obtain ⟨o', he, rfl⟩ := (Thread.block_simulates img).exec h (Thread.Inside.refl t)
  exact Thread.Exec.of_sem he

/-- A thread's execution by blocks is its execution by instructions. -/
theorem Thread.exec_iff_instr : Thread.Exec img t o ↔ (Thread.instrSem img).Exec t o :=
  ⟨Thread.Exec.instr, Thread.Exec.of_instr⟩

end X86Proofs.VM
