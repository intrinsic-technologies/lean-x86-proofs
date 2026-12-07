import X86Proofs.VM.Image
import X86Proofs.CFG.Instruction
import X86Proofs.CFG.Lemma.IR

/-!
# Threads, and one thread's step

A thread is one activation
stack of the VM running an image. Its position is inside a block of a function: the block, how
many of its instructions have run, and a cursor in its body (`CFG.Cursor`). Its frames are the
calls it is inside, each naming the caller and the block it resumes, never an address, and, on a
process, the signal handlers it is running:

- `Frame.call f k guard`: a call from `f`, resuming at its block `k` on a return whose tag is
  `guard` (any return if there is no guard); `Frame.restorer`: a signal handler's return, into the
  function at the address it pops; `Frame.signal r`: under a handler, where the thread it
  interrupted goes on.
- `Resume`: where a thread goes on when the kernel returns it to user mode: after a `syscall` or a
  trap in block `site` of `fn`, at block `cont` (or `site` again), with its stack (`Resume.block`),
  a preempted thread where it stopped (`Resume.thread`), or, after a handler's `rt_sigreturn`,
  where the thread it interrupted goes on (`Resume.sigreturn r`).

`Thread.enter img f b args store stack` is block `b` of `f` with its arguments, none of its
instructions run (`none` if `f` or `b` is not there); `Thread.enterFn` is the function's entry
block, and `Thread.enterAt` the entry of the function `img.fnAt` names at an address.
`Thread.transfer img f b stack tr` is where a transfer of block `b` of `f` takes the thread, the
whole of name resolution, by the doc's table: a jump or a call to a local block, a function by
name, or through a pointer (`.dyn`: the address is the last argument, `dynAddr`, the callee's
arguments the first `Reg.count`, `dynArgs`); a `syscall` or a trap to the kernel
(`.kernel args store (.block f b k stack)`); `rt_sigreturn` to the kernel, going on at the
innermost signal frame (`Frame.innermostSignal`), its resumption tagged `.sigreturn` so that a
relation on kernel entries tells it from the `syscall` the handler interrupted; a return into the
frame on top (`Thread.ret`).
A frame's guard accepts a return's tag as the lifted dialect does (`Frame.accepts`).

`Thread.step img t` runs one instruction, as the block's instruction counts say where
instructions end; the block's last instruction also runs the rest of the body and applies the
transfer. `Thread.blockStep` runs the whole rest of the block. Both evaluate with
`dialect img.code`.

The equations of `enter`, `enterFn`, `enterAt`, `transfer` (one per case of the table), `ret`,
`step` and `blockStep` are `@[simp]` lemmas or named lemmas below, for downstream proofs.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

mutual

/-- A frame of a thread's stack. -/
inductive Frame (σ : Type) where
  /-- A call from `fn`: its block `cont` resumes on a return whose tag is `guard` (any return if
  there is no guard). -/
  | call (fn : Sym) (cont : Nat) (guard : Option Value)
  /-- A signal handler's return: into the function at the address it pops. -/
  | restorer
  /-- Under a signal handler: where the thread it interrupted goes on. -/
  | signal (r : Resume σ)

/-- Where a thread goes on when the kernel returns it to user mode. -/
inductive Resume (σ : Type) where
  /-- After a `syscall` or a trap in block `site` of `fn`: at block `cont`, or at `site` again,
  with the stack `stack`. -/
  | block (fn : Sym) (site cont : Nat) (stack : List (Frame σ))
  /-- A preempted thread: where it stopped, its registers unchanged. -/
  | thread (t : Thread σ)
  /-- After `rt_sigreturn` from a handler that interrupted `r`: where `r` goes on. The kernel entry
  is the restorer's `rt_sigreturn`, not the call `r` may be the resumption of, so a relation that
  asks for a block's resumption (`.block`) allows no thread at it. -/
  | sigreturn (r : Resume σ)

/-- One activation stack: in block `label` of function `fn`, `index` of the block's instructions
run, at `cursor` in its body, inside the frames `stack` (innermost first). -/
structure Thread (σ : Type) where
  fn : Sym
  label : Nat
  index : Nat
  cursor : CFG.Cursor (OpOn σ) Value σ Target Target.sig Reg.count
  stack : List (Frame σ)

end

/-- Where a thread's step goes. -/
inductive Thread.Outcome (σ : Type) where
  /-- On, as thread `t`. -/
  | next (t : Thread σ)
  /-- A return with no frame left. -/
  | done (o : CFG.Output Value σ Reg.count)
  /-- A `syscall`, a trap or `rt_sigreturn`, with the registers `args` and the store `store` at the
  transfer: the kernel's turn, then `r`. -/
  | kernel (args : CFG.Values Value Reg.count) (store : σ) (r : Resume σ)
  /-- Stuck. -/
  | stuck

variable {σ : Type}

/-- Whether a block ends in a `syscall`: its terminator is a call of `.sys`, not of `.trap` (a
`hlt`, `ud2` or `int3`) or a jump to `.sigreturn`. -/
def Body.callsSys {n : Nat} : Body σ n → Bool
  | .letOp _ _ next => Body.callsSys next
  | .terminate (.call ⟨.sys, _⟩ _) => true
  | .terminate _ => false

/-- Operations in front of a body leave its terminator: it ends in a `syscall` as the body does. -/
@[simp] theorem Body.callsSys_append {n m : Nat} (ops : CFG.Ops (OpOn σ) n m) (body : Body σ m) :
    Body.callsSys (ops.append body) = Body.callsSys body := by
  induction ops with
  | nil => rfl
  | letOp op operands next ih => exact ih body

/-- A thread, if there is one, as an outcome: on as it, or stuck. -/
def Thread.Outcome.ofOption : Option (Thread σ) → Thread.Outcome σ
  | some t => .next t
  | none => .stuck

/-- A thread goes on as itself. -/
@[simp] theorem Thread.Outcome.ofOption_some (t : Thread σ) :
    Thread.Outcome.ofOption (some t) = .next t := rfl

/-- No thread is stuck. -/
@[simp] theorem Thread.Outcome.ofOption_none :
    Thread.Outcome.ofOption (none : Option (Thread σ)) = .stuck := rfl

/-- Going on as `t` is having `t`. -/
@[simp] theorem Thread.Outcome.ofOption_eq_next {o : Option (Thread σ)} {t : Thread σ} :
    Thread.Outcome.ofOption o = .next t ↔ o = some t := by
  cases o <;> simp [Thread.Outcome.ofOption]

/-- An optional thread never returns. -/
@[simp] theorem Thread.Outcome.ofOption_ne_done {o : Option (Thread σ)}
    {out : CFG.Output Value σ Reg.count} : Thread.Outcome.ofOption o ≠ .done out := by
  cases o <;> simp [Thread.Outcome.ofOption]

/-- An optional thread never enters the kernel. -/
@[simp] theorem Thread.Outcome.ofOption_ne_kernel {o : Option (Thread σ)}
    {args : CFG.Values Value Reg.count} {m : σ} {r : Resume σ} :
    Thread.Outcome.ofOption o ≠ .kernel args m r := by
  cases o <;> simp [Thread.Outcome.ofOption]

/-- The thread with its stack replaced. -/
def Thread.withStack (t : Thread σ) (stack : List (Frame σ)) : Thread σ :=
  { t with stack := stack }

/-- The thread with its store replaced (on a process, by the machine's kernel data, since a parked
thread's copy goes stale). -/
def Thread.withStore (t : Thread σ) (m : σ) : Thread σ :=
  { t with cursor := { t.cursor with store := m } }

/-- The address of a thread's next instruction: instruction `t.index` of its block, at its
function's placement (`Placement.pc`); `none` for a function the image does not register. The bare
machine's run goes there (`Thread.RunAddr`, `VM/Diverge.lean`); the LinuxUser VM's `Thread.pc` is
it by another name. -/
def Thread.nextAddr (img : Image σ) (t : Thread σ) : Option (BitVec 64) :=
  (img.entry t.fn).map fun e => e.place.pc e.fn.code (e.fn.code.firsts.get t.label + t.index)

/-- Replacing the stack keeps the function. -/
@[simp] theorem Thread.withStack_fn (t : Thread σ) (s : List (Frame σ)) :
    (t.withStack s).fn = t.fn := rfl
/-- Replacing the stack keeps the block. -/
@[simp] theorem Thread.withStack_label (t : Thread σ) (s : List (Frame σ)) :
    (t.withStack s).label = t.label := rfl
/-- Replacing the stack keeps the instructions run. -/
@[simp] theorem Thread.withStack_index (t : Thread σ) (s : List (Frame σ)) :
    (t.withStack s).index = t.index := rfl
/-- Replacing the stack keeps the cursor. -/
@[simp] theorem Thread.withStack_cursor (t : Thread σ) (s : List (Frame σ)) :
    (t.withStack s).cursor = t.cursor := rfl
/-- The replaced stack. -/
@[simp] theorem Thread.withStack_stack (t : Thread σ) (s : List (Frame σ)) :
    (t.withStack s).stack = s := rfl
/-- The last stack replacement wins. -/
@[simp] theorem Thread.withStack_withStack (t : Thread σ) (s s' : List (Frame σ)) :
    (t.withStack s).withStack s' = t.withStack s' := rfl
/-- A thread with its own stack. -/
@[simp] theorem Thread.withStack_self (t : Thread σ) : t.withStack t.stack = t := by
  cases t; rfl

/-- Replacing the store keeps the function. -/
@[simp] theorem Thread.withStore_fn (t : Thread σ) (m : σ) : (t.withStore m).fn = t.fn := rfl
/-- Replacing the store keeps the block. -/
@[simp] theorem Thread.withStore_label (t : Thread σ) (m : σ) :
    (t.withStore m).label = t.label := rfl
/-- Replacing the store keeps the instructions run. -/
@[simp] theorem Thread.withStore_index (t : Thread σ) (m : σ) :
    (t.withStore m).index = t.index := rfl
/-- Replacing the store keeps the stack. -/
@[simp] theorem Thread.withStore_stack (t : Thread σ) (m : σ) :
    (t.withStore m).stack = t.stack := rfl
/-- The replaced store. -/
@[simp] theorem Thread.withStore_store (t : Thread σ) (m : σ) :
    (t.withStore m).cursor.store = m := rfl

/-! ## Entering blocks -/

/-- Block `b` of function `f` of the image, with its arguments `args` and the store, none of its
instructions run, inside the frames `stack`; `none` if `f` is not registered or has no block
`b`. -/
def Thread.enter (img : Image σ) (f : Sym) (b : Nat) (args : CFG.Values Value Reg.count)
    (store : σ) (stack : List (Frame σ)) : Option (Thread σ) :=
  match img.func f with
  | none => none
  | some F =>
    match F.blocks b with
    | none => none
    | some body => some ⟨f, b, 0, ⟨args, body, store⟩, stack⟩

/-- The entry block of function `f` of the image. -/
def Thread.enterFn (img : Image σ) (f : Sym) (args : CFG.Values Value Reg.count) (store : σ)
    (stack : List (Frame σ)) : Option (Thread σ) :=
  match img.func f with
  | none => none
  | some F => Thread.enter img f F.entry args store stack

/-- The entry block of the function at address `a` (`img.fnAt`). -/
def Thread.enterAt (img : Image σ) (a : BitVec 64) (args : CFG.Values Value Reg.count) (store : σ)
    (stack : List (Frame σ)) : Option (Thread σ) :=
  match img.fnAt a with
  | none => none
  | some f => Thread.enterFn img f args store stack

variable {img : Image σ} {f g : Sym} {b k : Nat} {args : CFG.Values Value Reg.count} {m : σ}
  {stack : List (Frame σ)} {F : Func σ}

/-- A block of a registered function. -/
@[simp] theorem Thread.enter_of_func (hF : img.func f = some F) (b : Nat)
    (args : CFG.Values Value Reg.count) (m : σ) (stack : List (Frame σ)) :
    Thread.enter img f b args m stack =
      (F.blocks b).map fun body => ⟨f, b, 0, ⟨args, body, m⟩, stack⟩ := by
  simp only [Thread.enter, hF]
  cases F.blocks b <;> rfl

/-- A block of a registered function that has it. -/
theorem Thread.enter_of_blocks {body : Body σ} (hF : img.func f = some F)
    (hb : F.blocks b = some body) (args : CFG.Values Value Reg.count) (m : σ)
    (stack : List (Frame σ)) :
    Thread.enter img f b args m stack = some ⟨f, b, 0, ⟨args, body, m⟩, stack⟩ := by
  simp [hF, hb]

/-- A function the image does not register: no block. -/
@[simp] theorem Thread.enter_of_func_none (hF : img.func f = none) (b : Nat)
    (args : CFG.Values Value Reg.count) (m : σ) (stack : List (Frame σ)) :
    Thread.enter img f b args m stack = none := by
  simp [Thread.enter, hF]

/-- What entering a block gives. -/
theorem Thread.enter_eq_some {t : Thread σ} (h : Thread.enter img f b args m stack = some t) :
    ∃ F body, img.func f = some F ∧ F.blocks b = some body ∧
      t = ⟨f, b, 0, ⟨args, body, m⟩, stack⟩ := by
  unfold Thread.enter at h
  split at h
  · exact nomatch h
  · rename_i F hF
    split at h
    · exact nomatch h
    · rename_i body hb
      exact ⟨F, body, hF, hb, (Option.some.inj h).symm⟩

/-- Entering a block with another stack: the same thread with that stack. -/
theorem Thread.enter_stack (stack' : List (Frame σ)) :
    Thread.enter img f b args m stack' =
      (Thread.enter img f b args m stack).map (·.withStack stack') := by
  unfold Thread.enter
  split
  · rfl
  · split <;> rfl

/-- The entry block of a registered function. -/
@[simp] theorem Thread.enterFn_of_func (hF : img.func f = some F)
    (args : CFG.Values Value Reg.count) (m : σ) (stack : List (Frame σ)) :
    Thread.enterFn img f args m stack = Thread.enter img f F.entry args m stack := by
  simp only [Thread.enterFn, hF]

/-- A function the image does not register: no entry. -/
@[simp] theorem Thread.enterFn_of_func_none (hF : img.func f = none)
    (args : CFG.Values Value Reg.count) (m : σ) (stack : List (Frame σ)) :
    Thread.enterFn img f args m stack = none := by
  simp [Thread.enterFn, hF]

/-- What entering a function gives. -/
theorem Thread.enterFn_eq_some {t : Thread σ}
    (h : Thread.enterFn img f args m stack = some t) :
    ∃ F body, img.func f = some F ∧ F.blocks F.entry = some body ∧
      t = ⟨f, F.entry, 0, ⟨args, body, m⟩, stack⟩ := by
  unfold Thread.enterFn at h
  split at h
  · exact nomatch h
  · rename_i F hF
    obtain ⟨F', body, hF', hb, rfl⟩ := Thread.enter_eq_some h
    rw [hF] at hF'
    obtain rfl := Option.some.inj hF'
    exact ⟨F, body, hF, hb, rfl⟩

/-- Entering a function with another stack: the same thread with that stack. -/
theorem Thread.enterFn_stack (stack' : List (Frame σ)) :
    Thread.enterFn img f args m stack' =
      (Thread.enterFn img f args m stack).map (·.withStack stack') := by
  unfold Thread.enterFn
  split
  · rfl
  · exact Thread.enter_stack stack'

/-- The function at an address the image resolves. -/
@[simp] theorem Thread.enterAt_of_fnAt {a : BitVec 64} (h : img.fnAt a = some g)
    (args : CFG.Values Value Reg.count) (m : σ) (stack : List (Frame σ)) :
    Thread.enterAt img a args m stack = Thread.enterFn img g args m stack := by
  simp only [Thread.enterAt, h]

/-- An address the image does not resolve: no entry. -/
@[simp] theorem Thread.enterAt_of_fnAt_none {a : BitVec 64} (h : img.fnAt a = none)
    (args : CFG.Values Value Reg.count) (m : σ) (stack : List (Frame σ)) :
    Thread.enterAt img a args m stack = none := by
  simp only [Thread.enterAt, h]

/-- Entering the function at an address with another stack: the same thread with that stack. -/
theorem Thread.enterAt_stack {a : BitVec 64} (stack' : List (Frame σ)) :
    Thread.enterAt img a args m stack' =
      (Thread.enterAt img a args m stack).map (·.withStack stack') := by
  unfold Thread.enterAt
  split
  · rfl
  · exact Thread.enterFn_stack stack'

/-- Entering a block, a function or the function at an address gives a thread with the stack it
was given. -/
theorem Thread.enter_stack_eq {t : Thread σ} (h : Thread.enter img f b args m stack = some t) :
    t.stack = stack := by
  obtain ⟨_, _, _, _, rfl⟩ := Thread.enter_eq_some h
  rfl

/-- Entering a function gives a thread with the stack it was given. -/
theorem Thread.enterFn_stack_eq {t : Thread σ}
    (h : Thread.enterFn img f args m stack = some t) : t.stack = stack := by
  obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some h
  rfl

/-- Entering the function at an address gives a thread with the stack it was given. -/
theorem Thread.enterAt_stack_eq {a : BitVec 64} {t : Thread σ}
    (h : Thread.enterAt img a args m stack = some t) : t.stack = stack := by
  unfold Thread.enterAt at h
  split at h
  · exact nomatch h
  · exact Thread.enterFn_stack_eq h

/-! ## Transfers -/

/-- The address a call or jump through a pointer goes to: its last argument. -/
def dynAddr (args : CFG.Values Value (Reg.count + 1)) : BitVec 64 := args[Reg.count].get 64

/-- The callee's arguments of a call or jump through a pointer: the first `Reg.count`. -/
def dynArgs (args : CFG.Values Value (Reg.count + 1)) : CFG.Values Value Reg.count := args.pop

/-- The address of a pointer edge `regs ++ #v[a]`: the value `a`'s. -/
@[simp] theorem dynAddr_select {n : Nat} (scope : CFG.Values Value n)
    (regs : Vector (Fin n) Reg.count) (a : Fin n) :
    dynAddr (scope.select (regs ++ #v[a])) = scope[a].get 64 := by
  simp [dynAddr]

/-- The callee's arguments of a pointer edge `regs ++ #v[a]`: the values `regs`. -/
@[simp] theorem dynArgs_select {n : Nat} (scope : CFG.Values Value n)
    (regs : Vector (Fin n) Reg.count) (a : Fin n) :
    dynArgs (scope.select (regs ++ #v[a])) = scope.select regs := by
  apply Vector.ext
  intro i hi
  simp [dynArgs, hi]

/-- A frame guarded by `guard` accepts a return tagged `tag`: it has no guard, or the tag is the
guard, as the lifted dialect accepts (`dialect`). -/
def Frame.accepts (guard tag : Option Value) : Bool :=
  match guard, tag with
  | none, _ => true
  | some g, some t => decide (g = t)
  | some _, none => false

/-- A frame with no guard accepts any return. -/
@[simp] theorem Frame.accepts_none (tag : Option Value) : Frame.accepts none tag = true := rfl

/-- A guarded frame accepts a tag equal to its guard. -/
@[simp] theorem Frame.accepts_some_some (g t : Value) :
    Frame.accepts (some g) (some t) = decide (g = t) := rfl

/-- A guarded frame accepts no untagged return. -/
@[simp] theorem Frame.accepts_some_none (g : Value) : Frame.accepts (some g) none = false := rfl

/-- A tag equal to the guard is accepted. -/
theorem Frame.accepts_self (g : Option Value) (v : Value) (h : g = some v) :
    Frame.accepts g (some v) = true := by
  subst h; simp

/-- `Frame.accepts` is the lifted dialect's acceptance of a CFG frame. -/
theorem Frame.accepts_eq_dialect [PhysicalMemory σ] [WriteGuard σ] (code : CodeMap)
    (fr : CFG.StackFrame Value Target Target.sig Reg.count) (tag : Option Value) :
    fr.Accepts (dialect (σ := σ) code) tag = Frame.accepts fr.guard tag := by
  obtain ⟨_, _, _, guard⟩ := fr
  cases guard <;> cases tag <;> rfl

/-- The innermost signal frame of a stack: where the thread a handler interrupted goes on. -/
def Frame.innermostSignal : List (Frame σ) → Option (Resume σ)
  | [] => none
  | .signal r :: _ => some r
  | _ :: rest => Frame.innermostSignal rest

/-- No frame, no signal frame. -/
@[simp] theorem Frame.innermostSignal_nil :
    Frame.innermostSignal ([] : List (Frame σ)) = none := rfl
/-- A signal frame on top is the innermost. -/
@[simp] theorem Frame.innermostSignal_signal (r : Resume σ) (rest : List (Frame σ)) :
    Frame.innermostSignal (.signal r :: rest) = some r := rfl
/-- A call frame on top is skipped. -/
@[simp] theorem Frame.innermostSignal_call (f : Sym) (k : Nat) (guard : Option Value)
    (rest : List (Frame σ)) :
    Frame.innermostSignal (.call f k guard :: rest) = Frame.innermostSignal rest := rfl
/-- A restorer frame on top is skipped. -/
@[simp] theorem Frame.innermostSignal_restorer (rest : List (Frame σ)) :
    Frame.innermostSignal (.restorer :: rest) = Frame.innermostSignal rest := rfl

/-- A return of `o` into the frames `stack`: with no frame, the outermost return; into a call
frame, at its continuation if its guard accepts the tag; into a restorer frame, at the entry of
the function at the address the tag is; into a signal frame, stuck (a handler returns through its
restorer). -/
def Thread.ret (img : Image σ) : List (Frame σ) → CFG.Output Value σ Reg.count → Thread.Outcome σ
  | [], o => .done o
  | .call g k guard :: rest, o =>
    if Frame.accepts guard o.tag then .ofOption (Thread.enter img g k o.values o.store rest)
    else .stuck
  | .restorer :: rest, o =>
    match o.tag with
    | some tag => .ofOption (Thread.enterAt img (tag.get 64) o.values o.store rest)
    | none => .stuck
  | .signal _ :: _, _ => .stuck

/-- Where a transfer of block `b` of function `f` takes a thread with frames `stack` (the doc's
table): the whole of name resolution. -/
def Thread.transfer (img : Image σ) (f : Sym) (b : Nat) (stack : List (Frame σ)) :
    CFG.Transfer Value σ Target Target.sig Reg.count → Thread.Outcome σ
  | .jump ⟨.local b', args, m⟩ => .ofOption (Thread.enter img f b' args m stack)
  | .jump ⟨.fn g, args, m⟩ => .ofOption (Thread.enterFn img g args m stack)
  | .jump ⟨.dyn, args, m⟩ => .ofOption (Thread.enterAt img (dynAddr args) (dynArgs args) m stack)
  | .jump ⟨.sigreturn, args, m⟩ =>
    match Frame.innermostSignal stack with
    | some r => .kernel args m (.sigreturn r)
    | none => .stuck
  | .call ⟨.local b', args, m⟩ ⟨.local k, _, _, guard⟩ =>
    .ofOption (Thread.enter img f b' args m (.call f k guard :: stack))
  | .call ⟨.fn g, args, m⟩ ⟨.local k, _, _, guard⟩ =>
    .ofOption (Thread.enterFn img g args m (.call f k guard :: stack))
  | .call ⟨.dyn, args, m⟩ ⟨.local k, _, _, guard⟩ =>
    .ofOption (Thread.enterAt img (dynAddr args) (dynArgs args) m (.call f k guard :: stack))
  | .call ⟨.sys, args, m⟩ ⟨.local k, _, _, _⟩ => .kernel args m (.block f b k stack)
  | .call ⟨.trap, args, m⟩ ⟨.local k, _, _, _⟩ => .kernel args m (.block f b k stack)
  | .returned o => Thread.ret img stack o
  | _ => .stuck

/-! ### The transfer's equations, case by case -/

section TransferEqns

variable (img : Image σ) (f : Sym) (b : Nat) (stack : List (Frame σ))

/-- A jump to a block of the same function: that block, the same stack. -/
@[simp] theorem Thread.transfer_jump_local (b' : Nat) (args : CFG.Values Value Reg.count) (m : σ) :
    Thread.transfer img f b stack (.jump ⟨.local b', args, m⟩) =
      .ofOption (Thread.enter img f b' args m stack) := rfl

/-- A jump to a function by name (a tail call): its entry, the same stack. -/
@[simp] theorem Thread.transfer_jump_fn (g : Sym) (args : CFG.Values Value Reg.count) (m : σ) :
    Thread.transfer img f b stack (.jump ⟨.fn g, args, m⟩) =
      .ofOption (Thread.enterFn img g args m stack) := rfl

/-- A jump through a pointer: the entry of the function at the address, the same stack. -/
@[simp] theorem Thread.transfer_jump_dyn (args : CFG.Values Value (Reg.count + 1)) (m : σ) :
    Thread.transfer img f b stack (.jump ⟨.dyn, args, m⟩) =
      .ofOption (Thread.enterAt img (dynAddr args) (dynArgs args) m stack) := rfl

/-- A jump to the kernel by `syscall` is stuck (the IR's `syscall` is a call). -/
@[simp] theorem Thread.transfer_jump_sys (args : CFG.Values Value Reg.count) (m : σ) :
    Thread.transfer img f b stack (.jump ⟨.sys, args, m⟩) = .stuck := rfl

/-- A jump to the kernel by a trap is stuck (the IR's trap is a call). -/
@[simp] theorem Thread.transfer_jump_trap (args : CFG.Values Value Reg.count) (m : σ) :
    Thread.transfer img f b stack (.jump ⟨.trap, args, m⟩) = .stuck := rfl

/-- `rt_sigreturn`: the kernel, going on at the innermost signal frame (tagged `.sigreturn`);
stuck if there is none. -/
@[simp] theorem Thread.transfer_jump_sigreturn (args : CFG.Values Value Reg.count) (m : σ) :
    Thread.transfer img f b stack (.jump ⟨.sigreturn, args, m⟩) =
      match Frame.innermostSignal stack with
      | some r => .kernel args m (.sigreturn r)
      | none => .stuck := rfl

/-- `rt_sigreturn` under a signal frame: the kernel, going on where the innermost signal frame
says (the frames above it dropped), tagged `.sigreturn`. -/
theorem Thread.transfer_jump_sigreturn_of {r : Resume σ}
    (h : Frame.innermostSignal stack = some r) (args : CFG.Values Value Reg.count) (m : σ) :
    Thread.transfer img f b stack (.jump ⟨.sigreturn, args, m⟩) =
      .kernel args m (.sigreturn r) := by
  simp [h]

variable {size : Nat} (k : Nat) (kept : CFG.Values Value size)
  (arity : Reg.count + size = Target.sig (.local k)) (guard : Option Value)

/-- A call to a block of the same function: that block, the call frame pushed. -/
@[simp] theorem Thread.transfer_call_local (b' : Nat) (args : CFG.Values Value Reg.count)
    (m : σ) :
    Thread.transfer img f b stack (.call ⟨.local b', args, m⟩ ⟨.local k, kept, arity, guard⟩) =
      .ofOption (Thread.enter img f b' args m (.call f k guard :: stack)) := rfl

/-- A call by name: the callee's entry, the call frame pushed. -/
@[simp] theorem Thread.transfer_call_fn (g : Sym) (args : CFG.Values Value Reg.count) (m : σ) :
    Thread.transfer img f b stack (.call ⟨.fn g, args, m⟩ ⟨.local k, kept, arity, guard⟩) =
      .ofOption (Thread.enterFn img g args m (.call f k guard :: stack)) := rfl

/-- A call through a pointer: the entry of the function at the address, the call frame pushed. -/
@[simp] theorem Thread.transfer_call_dyn (args : CFG.Values Value (Reg.count + 1)) (m : σ) :
    Thread.transfer img f b stack (.call ⟨.dyn, args, m⟩ ⟨.local k, kept, arity, guard⟩) =
      .ofOption (Thread.enterAt img (dynAddr args) (dynArgs args) m
        (.call f k guard :: stack)) := rfl

/-- A `syscall`: the kernel, going on at the continuation (or the site again) with the stack. -/
@[simp] theorem Thread.transfer_call_sys (args : CFG.Values Value Reg.count) (m : σ) :
    Thread.transfer img f b stack (.call ⟨.sys, args, m⟩ ⟨.local k, kept, arity, guard⟩) =
      .kernel args m (.block f b k stack) := rfl

/-- A trap: the kernel, going on at the continuation (or the site again) with the stack. -/
@[simp] theorem Thread.transfer_call_trap (args : CFG.Values Value Reg.count) (m : σ) :
    Thread.transfer img f b stack (.call ⟨.trap, args, m⟩ ⟨.local k, kept, arity, guard⟩) =
      .kernel args m (.block f b k stack) := rfl

/-- A call to `rt_sigreturn` is stuck (the IR's `rt_sigreturn` is a jump). -/
@[simp] theorem Thread.transfer_call_sigreturn (args : CFG.Values Value Reg.count) (m : σ)
    (fr : CFG.StackFrame Value Target Target.sig Reg.count) :
    Thread.transfer img f b stack (.call ⟨.sigreturn, args, m⟩ fr) = .stuck := by
  obtain ⟨target, _, _, _⟩ := fr
  cases target <;> rfl

/-! The same for a frame given by its fields' facts. -/

variable {k} in
/-- `Thread.transfer_call_local` for a frame whose target is block `k`. -/
theorem Thread.transfer_call_local_of (b' : Nat) (args : CFG.Values Value Reg.count) (m : σ)
    {fr : CFG.StackFrame Value Target Target.sig Reg.count} (hk : fr.target = .local k) :
    Thread.transfer img f b stack (.call ⟨.local b', args, m⟩ fr) =
      .ofOption (Thread.enter img f b' args m (.call f k fr.guard :: stack)) := by
  obtain ⟨target, _, _, _⟩ := fr
  cases hk
  rfl

variable {k} in
/-- `Thread.transfer_call_fn` for a frame whose target is block `k`. -/
theorem Thread.transfer_call_fn_of (g : Sym) (args : CFG.Values Value Reg.count) (m : σ)
    {fr : CFG.StackFrame Value Target Target.sig Reg.count} (hk : fr.target = .local k) :
    Thread.transfer img f b stack (.call ⟨.fn g, args, m⟩ fr) =
      .ofOption (Thread.enterFn img g args m (.call f k fr.guard :: stack)) := by
  obtain ⟨target, _, _, _⟩ := fr
  cases hk
  rfl

variable {k} in
/-- `Thread.transfer_call_dyn` for a frame whose target is block `k`. -/
theorem Thread.transfer_call_dyn_of (args : CFG.Values Value (Reg.count + 1)) (m : σ)
    {fr : CFG.StackFrame Value Target Target.sig Reg.count} (hk : fr.target = .local k) :
    Thread.transfer img f b stack (.call ⟨.dyn, args, m⟩ fr) =
      .ofOption (Thread.enterAt img (dynAddr args) (dynArgs args) m
        (.call f k fr.guard :: stack)) := by
  obtain ⟨target, _, _, _⟩ := fr
  cases hk
  rfl

variable {k} in
/-- `Thread.transfer_call_sys` for a frame whose target is block `k`. -/
theorem Thread.transfer_call_sys_of (args : CFG.Values Value Reg.count) (m : σ)
    {fr : CFG.StackFrame Value Target Target.sig Reg.count} (hk : fr.target = .local k) :
    Thread.transfer img f b stack (.call ⟨.sys, args, m⟩ fr) =
      .kernel args m (.block f b k stack) := by
  obtain ⟨target, _, _, _⟩ := fr
  cases hk
  rfl

variable {k} in
/-- `Thread.transfer_call_trap` for a frame whose target is block `k`. -/
theorem Thread.transfer_call_trap_of (args : CFG.Values Value Reg.count) (m : σ)
    {fr : CFG.StackFrame Value Target Target.sig Reg.count} (hk : fr.target = .local k) :
    Thread.transfer img f b stack (.call ⟨.trap, args, m⟩ fr) =
      .kernel args m (.block f b k stack) := by
  obtain ⟨target, _, _, _⟩ := fr
  cases hk
  rfl

/-- A call whose continuation is not a block of the same function is stuck. -/
theorem Thread.transfer_call_nonlocal (loc : CFG.Location Value σ Target Target.sig)
    (fr : CFG.StackFrame Value Target Target.sig Reg.count) (hk : ∀ k, fr.target ≠ .local k) :
    Thread.transfer img f b stack (.call loc fr) = .stuck := by
  obtain ⟨label, _, _⟩ := loc
  obtain ⟨target, _, _, _⟩ := fr
  cases target with
  | «local» k => exact absurd rfl (hk k)
  | _ => cases label <;> rfl

/-- A return: into the frame on top (`Thread.ret`). -/
@[simp] theorem Thread.transfer_returned (o : CFG.Output Value σ Reg.count) :
    Thread.transfer img f b stack (.returned o) = Thread.ret img stack o := rfl

/-- A stuck block is stuck. -/
@[simp] theorem Thread.transfer_stuck : Thread.transfer img f b stack .stuck = .stuck := rfl

/-- A return with no frame left: the outermost return. -/
@[simp] theorem Thread.ret_nil (o : CFG.Output Value σ Reg.count) :
    Thread.ret img [] o = .done o := rfl

/-- A return into a call frame: its continuation if its guard accepts the tag, else stuck. -/
@[simp] theorem Thread.ret_call (g : Sym) (k : Nat) (guard : Option Value) (rest : List (Frame σ))
    (o : CFG.Output Value σ Reg.count) :
    Thread.ret img (.call g k guard :: rest) o =
      if Frame.accepts guard o.tag then .ofOption (Thread.enter img g k o.values o.store rest)
      else .stuck := rfl

/-- A return into a restorer frame: the entry of the function at the address the tag is. -/
@[simp] theorem Thread.ret_restorer (rest : List (Frame σ)) (o : CFG.Output Value σ Reg.count) :
    Thread.ret img (.restorer :: rest) o =
      match o.tag with
      | some tag => .ofOption (Thread.enterAt img (tag.get 64) o.values o.store rest)
      | none => .stuck := rfl

/-- A return into a signal frame is stuck: a handler returns through its restorer. -/
@[simp] theorem Thread.ret_signal (r : Resume σ) (rest : List (Frame σ))
    (o : CFG.Output Value σ Reg.count) : Thread.ret img (.signal r :: rest) o = .stuck := rfl

end TransferEqns

/-- A return into a call frame whose guard accepts its tag: the caller's continuation. -/
theorem Thread.ret_call_of_accepts {g : Sym} {k : Nat} {guard : Option Value}
    {rest : List (Frame σ)} {o : CFG.Output Value σ Reg.count}
    (h : Frame.accepts guard o.tag = true) :
    Thread.ret img (.call g k guard :: rest) o =
      .ofOption (Thread.enter img g k o.values o.store rest) := by
  simp [h]

/-- A transfer that goes on, as a thread, under more frames: the same thread under them. A call
pushes its frame on the thread's stack and a return pops the top one, so the frames below are
never read. -/
theorem Thread.transfer_append_next {tr : CFG.Transfer Value σ Target Target.sig Reg.count}
    {u : Thread σ} (h : Thread.transfer img f b stack tr = .next u) (s : List (Frame σ)) :
    Thread.transfer img f b (stack ++ s) tr = .next (u.withStack (u.stack ++ s)) := by
  -- each case enters a block with a stack `x :: stack` or `stack`, or the rest of a stack
  have key : ∀ {o : Option (Thread σ)} {o' : Option (Thread σ)} (st : List (Frame σ)),
      o' = o.map (·.withStack (st ++ s)) → (∀ t, o = some t → t.stack = st) →
      Thread.Outcome.ofOption o = .next u →
        Thread.Outcome.ofOption o' = .next (u.withStack (u.stack ++ s)) := by
    intro o o' st ho' hst hu
    rw [Thread.Outcome.ofOption_eq_next] at hu
    subst hu
    rw [ho', hst u rfl]
    rfl
  match tr, h with
  | .jump ⟨.local b', args, m⟩, h =>
    exact key stack (Thread.enter_stack _) (fun _ => Thread.enter_stack_eq) h
  | .jump ⟨.fn g, args, m⟩, h =>
    exact key stack (Thread.enterFn_stack _) (fun _ => Thread.enterFn_stack_eq) h
  | .jump ⟨.dyn, args, m⟩, h =>
    exact key stack (Thread.enterAt_stack _) (fun _ => Thread.enterAt_stack_eq) h
  | .jump ⟨.sys, args, m⟩, h => exact nomatch h
  | .jump ⟨.trap, args, m⟩, h => exact nomatch h
  | .jump ⟨.sigreturn, args, m⟩, h =>
    have h' := (Thread.transfer_jump_sigreturn img f b stack args m).symm.trans h
    split at h' <;> exact nomatch h'
  | .call ⟨label, args, m⟩ ⟨target, kept, arity, guard⟩, h =>
    cases target with
    | «local» k =>
      cases label with
      | «local» b' =>
        exact key (.call f k guard :: stack) (Thread.enter_stack _)
          (fun _ => Thread.enter_stack_eq) h
      | fn g =>
        exact key (.call f k guard :: stack) (Thread.enterFn_stack _)
          (fun _ => Thread.enterFn_stack_eq) h
      | dyn =>
        exact key (.call f k guard :: stack) (Thread.enterAt_stack _)
          (fun _ => Thread.enterAt_stack_eq) h
      | sys => exact nomatch h
      | trap => exact nomatch h
      | sigreturn => exact nomatch h
    | _ => cases label <;> exact nomatch h
  | .returned o, h =>
    simp only [Thread.transfer_returned] at h ⊢
    match stack, h with
    | [], h => exact nomatch h
    | .call g k guard :: rest, h =>
      simp only [List.cons_append, Thread.ret_call] at h ⊢
      split at h
      · rename_i hacc
        simp only [hacc, ↓reduceIte]
        exact key rest (Thread.enter_stack _) (fun _ => Thread.enter_stack_eq) h
      · exact nomatch h
    | .restorer :: rest, h =>
      simp only [List.cons_append, Thread.ret_restorer] at h ⊢
      split at h
      · exact key rest (Thread.enterAt_stack _) (fun _ => Thread.enterAt_stack_eq) h
      · exact nomatch h
    | .signal _ :: rest, h => exact nomatch h
  | .stuck, h => exact nomatch h

/-- A transfer that returns with no frame left is a return from an empty stack. -/
theorem Thread.transfer_eq_done {tr : CFG.Transfer Value σ Target Target.sig Reg.count}
    {o : CFG.Output Value σ Reg.count} (h : Thread.transfer img f b stack tr = .done o) :
    stack = [] ∧ tr = .returned o := by
  match tr, h with
  | .jump ⟨.local b', args, m⟩, h => exact absurd h Thread.Outcome.ofOption_ne_done
  | .jump ⟨.fn g, args, m⟩, h => exact absurd h Thread.Outcome.ofOption_ne_done
  | .jump ⟨.dyn, args, m⟩, h => exact absurd h Thread.Outcome.ofOption_ne_done
  | .jump ⟨.sys, args, m⟩, h => exact nomatch h
  | .jump ⟨.trap, args, m⟩, h => exact nomatch h
  | .jump ⟨.sigreturn, args, m⟩, h =>
    have h' := (Thread.transfer_jump_sigreturn img f b stack args m).symm.trans h
    split at h' <;> exact nomatch h'
  | .call ⟨label, args, m⟩ ⟨target, kept, arity, guard⟩, h =>
    cases target with
    | «local» k =>
      cases label with
      | «local» b' => exact absurd h Thread.Outcome.ofOption_ne_done
      | fn g => exact absurd h Thread.Outcome.ofOption_ne_done
      | dyn => exact absurd h Thread.Outcome.ofOption_ne_done
      | sys => exact nomatch h
      | trap => exact nomatch h
      | sigreturn => exact nomatch h
    | _ => cases label <;> exact nomatch h
  | .returned o', h =>
    simp only [Thread.transfer_returned] at h
    match stack, h with
    | [], h => exact ⟨rfl, by cases h; rfl⟩
    | .call g k guard :: rest, h =>
      simp only [Thread.ret_call] at h
      split at h
      · exact absurd h Thread.Outcome.ofOption_ne_done
      · exact nomatch h
    | .restorer :: rest, h =>
      simp only [Thread.ret_restorer] at h
      split at h
      · exact absurd h Thread.Outcome.ofOption_ne_done
      · exact nomatch h
    | .signal _ :: rest, h => exact nomatch h
  | .stuck, h => exact nomatch h

/-! ## The step -/

section Step

variable [PhysicalMemory σ] [WriteGuard σ]

/-- One instruction of a thread, as the block's instruction counts say where instructions end:
before the block's last instruction, its operations and the next position in the block; the
block's last instruction also runs the rest of the body, its terminator included, and applies the
transfer. Stuck in a function the image does not register. -/
noncomputable def Thread.step (img : Image σ) (t : Thread σ) : Thread.Outcome σ :=
  match img.func t.fn with
  | none => .stuck
  | some F =>
    let counts := F.counts t.label
    if h : t.index + 1 < counts.length then
      match t.cursor.advance (dialect img.code) counts[t.index] with
      | some c => .next { t with index := t.index + 1, cursor := c }
      | none => .stuck
    else Thread.transfer img t.fn t.label t.stack (t.cursor.finish (dialect img.code))

/-- The rest of a thread's block, its transfer applied (from a block's entry, the whole block).
Stuck in a function the image does not register. -/
noncomputable def Thread.blockStep (img : Image σ) (t : Thread σ) : Thread.Outcome σ :=
  match img.func t.fn with
  | none => .stuck
  | some _ => Thread.transfer img t.fn t.label t.stack (t.cursor.finish (dialect img.code))

variable {t : Thread σ}

/-- An instruction before its block's last: its operations, and the next position. -/
theorem Thread.step_inside (hF : img.func t.fn = some F)
    (h : t.index + 1 < (F.counts t.label).length) :
    t.step img =
      match t.cursor.advance (dialect img.code) (F.counts t.label)[t.index] with
      | some c => .next { t with index := t.index + 1, cursor := c }
      | none => .stuck := by
  simp only [Thread.step, hF, h, ↓reduceDIte]

/-- A block's last instruction: the rest of the block and its transfer. -/
theorem Thread.step_last (hF : img.func t.fn = some F)
    (h : ¬ t.index + 1 < (F.counts t.label).length) :
    t.step img = Thread.transfer img t.fn t.label t.stack (t.cursor.finish (dialect img.code)) := by
  simp only [Thread.step, hF, h, ↓reduceDIte]

/-- A thread of a function the image does not register is stuck. -/
@[simp] theorem Thread.step_of_func_none (hF : img.func t.fn = none) : t.step img = .stuck := by
  simp only [Thread.step, hF]

/-- The rest of a block of a registered function: its transfer. -/
theorem Thread.blockStep_of_func (hF : img.func t.fn = some F) :
    t.blockStep img =
      Thread.transfer img t.fn t.label t.stack (t.cursor.finish (dialect img.code)) := by
  simp only [Thread.blockStep, hF]

/-- A thread of a function the image does not register is stuck. -/
@[simp] theorem Thread.blockStep_of_func_none (hF : img.func t.fn = none) :
    t.blockStep img = .stuck := by
  simp only [Thread.blockStep, hF]

/-- A block step that does anything is in a registered function. -/
theorem Thread.blockStep_func {o : Thread.Outcome σ} (h : t.blockStep img = o)
    (ho : o ≠ .stuck) : ∃ F, img.func t.fn = some F := by
  cases hF : img.func t.fn with
  | none => rw [Thread.blockStep_of_func_none hF] at h; exact absurd h.symm ho
  | some F => exact ⟨F, rfl⟩

/-- An instruction step that does anything is in a registered function. -/
theorem Thread.step_func {o : Thread.Outcome σ} (h : t.step img = o) (ho : o ≠ .stuck) :
    ∃ F, img.func t.fn = some F := by
  cases hF : img.func t.fn with
  | none => rw [Thread.step_of_func_none hF] at h; exact absurd h.symm ho
  | some F => exact ⟨F, rfl⟩

/-- At a block's entry, the block step of a registered function runs its body from its
arguments. -/
theorem Thread.blockStep_enter {body : Body σ} (hF : img.func f = some F) :
    (⟨f, b, 0, ⟨args, body, m⟩, stack⟩ : Thread σ).blockStep img =
      Thread.transfer img f b stack (body.eval (dialect img.code) args m) := by
  simp only [Thread.blockStep, hF]
  rfl

/-- A block step under more frames, of a thread whose block step goes on: the same thread under
them. -/
theorem Thread.blockStep_append_next {u : Thread σ} (h : t.blockStep img = .next u)
    (s : List (Frame σ)) :
    (t.withStack (t.stack ++ s)).blockStep img = .next (u.withStack (u.stack ++ s)) := by
  obtain ⟨F, hF⟩ := Thread.blockStep_func h (by simp)
  rw [Thread.blockStep_of_func hF] at h
  rw [Thread.blockStep_of_func (t := t.withStack _) hF]
  exact Thread.transfer_append_next h s

/-- A block step that returns with no frame left is a return from an empty stack. -/
theorem Thread.blockStep_eq_done {o : CFG.Output Value σ Reg.count}
    (h : t.blockStep img = .done o) :
    t.stack = [] ∧ ∀ s : List (Frame σ), (t.withStack s).blockStep img = Thread.ret img s o := by
  obtain ⟨F, hF⟩ := Thread.blockStep_func h (by simp)
  rw [Thread.blockStep_of_func hF] at h
  obtain ⟨hs, htr⟩ := Thread.transfer_eq_done h
  refine ⟨hs, fun s => ?_⟩
  rw [Thread.blockStep_of_func (t := t.withStack s) hF]
  simp only [Thread.withStack_fn, Thread.withStack_label, Thread.withStack_stack,
    Thread.withStack_cursor, htr, Thread.transfer_returned]

end Step

end X86Proofs.VM
