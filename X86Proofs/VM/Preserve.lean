import X86Proofs.VM.Func
import X86Proofs.VM.Table
import X86Proofs.CFG.Lemma.IR

/-!
# Registers a lifted function passes through

This file states, and the kernel decides, a property of a lifted function's syntax: its blocks
carry the registers of a mask through unchanged, and so do the functions it calls. It is each
function's part of the image's summary (a lifted program's `M.Summary`), from which
`VM/Summary.lean` proves that every run of a function returns those registers as it found them.
GCC keeps a value in a caller-saved register (R10, R11, an XMM register) across a call of a
function it knows does not write it (`-fipa-ra`); such a call is
lifted as a call of the callee's *preserving copy*, whose certificate, not this file, makes the lift
sound, and whose summary says what the copy is for.

- **A block** passes the registers of a mask `m` through (`Body.passes m`, a `Bool` on the
  block's syntax): every way out of it, a jump's, a branch's or a switch case's arguments, a
  call's callee's arguments and a return's values, carries at position `r`, for each `r` of `m`,
  value `r` of the block's scope, its own argument `r` (the scope starts with the block's
  arguments, and operations only push); a block cut at an instruction that is not lifted
  is stuck there, and passes anything. `Body.passes_eval` (proved once): whatever the block's
  operations do, the location it jumps or calls to has the block's own arguments at `m`, and so do
  the values it returns.
- **Its targets** preserve them too (`Body.targetsPreserve m keepOf ks`): every function it
  calls or jumps to by name preserves at least `m` (`keepOf`, by name: the image's summary,
  `M.Summary`); it enters the kernel by
  `syscall` only if the kernel keeps at least `m` (`ks`, an assumption on the kernel the run
  theorem through it takes, `Resumes`), and calls or jumps through a pointer, traps or returns from
  a signal handler only if `m` is empty.
- **A function** preserves `m` (`Func.Preserves fn m keepOf ks`): each of its blocks passes
  `m` through and its targets preserve `m`. A function **never returns** (`Func.NeverReturns`): no
  block of it returns or makes a tail transfer. A lifted function's are decided by the kernel
  on its table of blocks (`Func.Preserves.ofTable`, `Func.NeverReturns.ofTable`), generic in the
  placement (`M.Summary`'s `summary_<F>`); a set the blocks do not pass through (a register a block
  writes, a callee whose table entry lacks it) makes the kernel reject that theorem. Every function
  preserves no register (`Func.Preserves.zero`).

**Runs.** That every run from a function's entry returns its entry values at `m` is
`VM/Summary.lean`'s `Thread.Exec.keeps`: an induction over the run, each block by `passes_eval`,
each callee by its table entry.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

variable {σ : Type}

/-- The values `l`, from position `j` on, pass the registers of `m` through: each position `j + i`
of `m` holds value `j + i`. Structural on the list, so that the kernel decides it on a literal
in one pass. -/
def passesFrom {n : Nat} (m : Nat) : Nat → List (Fin n) → Bool
  | _, [] => true
  | j, a :: as => (!(m.testBit j) || a.val.beq j) && passesFrom m (j + 1) as

theorem passesFrom_spec {n : Nat} {m : Nat} :
    ∀ {j : Nat} {l : List (Fin n)}, passesFrom m j l = true →
      ∀ i (h : i < l.length), m.testBit (j + i) = true → (l[i]).val = j + i
  | _, [], _, i, h, _ => absurd h (Nat.not_lt_zero i)
  | j, a :: as, hp, i, h, hbit => by
    simp only [passesFrom, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hp
    cases i with
    | zero =>
      rcases hp.1 with hb | hb
      · simp [hb] at hbit
      · simpa using Nat.eq_of_beq_eq_true hb
    | succ i =>
      have := passesFrom_spec hp.2 i (by simpa using h) (by rwa [Nat.add_assoc, Nat.add_comm 1])
      simpa [Nat.add_assoc, Nat.add_comm 1] using this

/-- An edge's arguments, or a return's values, pass the registers of `m` through: position `r`
holds value `r` for each `r` of `m`. -/
def passesArgs {n k : Nat} (m : Nat) (args : Vector (Fin n) k) : Bool :=
  passesFrom m 0 args.toList

theorem passesArgs_spec {n k : Nat} {m : Nat} {args : Vector (Fin n) k}
    (h : passesArgs m args = true) (r : Nat) (hr : r < k) (hbit : m.testBit r = true) :
    (args[r]).val = r := by
  have := passesFrom_spec h r (by simpa using hr) (by simpa using hbit)
  simpa [Vector.getElem_toList] using this

/-- The values `args` select from `scope` hold, at each position `r` of `m`, the scope's value
`r`, when they pass `m` through. -/
theorem passesArgs_select {Value : Type} {n k : Nat} {m : Nat} {args : Vector (Fin n) k}
    (h : passesArgs m args = true) (scope : Values Value n) (r : Nat) (hr : r < k) (hrn : r < n)
    (hbit : m.testBit r = true) : (scope.select args)[r] = scope[r] := by
  rw [Values.getElem_select]
  have := passesArgs_spec h r hr hbit
  have hfin : args[r] = ⟨r, hrn⟩ := Fin.ext this
  simp [hfin]

/-- A terminator passes the registers of `m` through (`Body.passes`). -/
def Terminator.passes {n : Nat} (m : Nat) :
    CFG.Terminator Target Target.sig Reg.count n → Bool
  | .br ⟨_, args⟩ => passesArgs m args
  | .condBr _ ⟨_, a⟩ ⟨_, b⟩ => passesArgs m a && passesArgs m b
  | .switchBr _ cases | .switchCall _ cases _ => cases.all fun (_, e) => passesArgs m e.arguments
  | .switch _ cases => cases.all fun c => passesArgs m c.2.arguments
  | .call ⟨_, args⟩ _ => passesArgs m args
  | .ret values _ => passesArgs m values

/-- An operation is a cut (`OpOn.cut`, an instruction that is not lifted): it is always
stuck, so the rest of its block is never reached (`cutBlock`). -/
def _root_.X86Proofs.Lift.OpOn.isCut {n : Nat} : OpOn σ n → Bool
  | .cut _ => true
  | _ => false

/-- A cut is stuck. -/
theorem _root_.X86Proofs.Lift.OpOn.eval_of_isCut [PhysicalMemory σ] [WriteGuard σ] (code : CodeMap) {n : Nat} {op : OpOn σ n}
    (h : op.isCut = true) (args : Values Value n) (mem : σ) : op.eval code args mem = none := by
  cases op <;> first | rfl | simp [OpOn.isCut] at h

/-- A block passes the registers of `m` through: every way out of it carries, at each position of
`m`, the block's own value there (module doc); the rest of a block after a cut is never reached.
Structural, so that the kernel decides it on a literal body without evaluating its operations. -/
def Body.passes (m : Nat) : {n : Nat} → Body σ n → Bool
  | _, .letOp op _ next => op.isCut || Body.passes m next
  | _, .terminate t => Terminator.passes m t

/-- A target preserves the registers of `m`: a block of the same function asks nothing here; a
function by name preserves at least `m` (`keepOf`); the kernel by `syscall`, after which the VM
goes on with the registers of the context the kernel leaves, if it keeps at least `m` (`ks`); a
pointer's target, whose function is not known, a trap (after which a signal handler may change the
context) and `rt_sigreturn`, only the empty set. -/
def Target.preserves (m : Nat) (keepOf : Sym → Nat) (ks : Nat) : Target → Bool
  | .local _ => true
  | .fn g => maskLe m (keepOf g)
  | .sys => maskLe m ks
  | .dyn | .trap | .sigreturn => m == 0

/-- A terminator's targets preserve the registers of `m` (`Body.targetsPreserve`). -/
def Terminator.targetsPreserve {n : Nat} (m : Nat) (keepOf : Sym → Nat) (ks : Nat) :
    CFG.Terminator Target Target.sig Reg.count n → Bool
  | .br ⟨t, _⟩ => t.preserves m keepOf ks
  | .condBr _ ⟨t, _⟩ ⟨u, _⟩ => t.preserves m keepOf ks && u.preserves m keepOf ks
  | .switchBr _ cases | .switchCall _ cases _ =>
      cases.all fun (_, e) => e.target.preserves m keepOf ks
  | .switch _ cases => cases.all fun c => c.2.target.preserves m keepOf ks
  | .call ⟨t, _⟩ _ => t.preserves m keepOf ks
  | .ret _ _ => true

/-- Every function a block calls or jumps to by name preserves the registers of `m`, the kernel it
enters by `syscall` keeps them, and it calls or jumps through no pointer unless `m` is empty. -/
def Body.targetsPreserve (m : Nat) (keepOf : Sym → Nat) (ks : Nat) :
    {n : Nat} → Body σ n → Bool
  | _, .letOp op _ next => op.isCut || Body.targetsPreserve m keepOf ks next
  | _, .terminate t => Terminator.targetsPreserve m keepOf ks t

/-- A transfer carries the values `scope` has at the positions of `m` below `Reg.count`: the
arguments of the location it jumps or calls to, or the values it returns. -/
def TransferPasses {n : Nat} (m : Nat) (scope : Values Value n) :
    CFG.Transfer Value σ Target Target.sig Reg.count → Prop
  | .jump loc => ∀ r (hr : r < Target.sig loc.label) (hrn : r < n), r < Reg.count →
      m.testBit r = true → loc.arguments[r] = scope[r]
  | .call loc _ => ∀ r (hr : r < Target.sig loc.label) (hrn : r < n), r < Reg.count →
      m.testBit r = true → loc.arguments[r] = scope[r]
  | .returned o => ∀ r (hr : r < Reg.count) (hrn : r < n), m.testBit r = true →
      o.values[r] = scope[r]
  | .stuck => True

/-- What a transfer carries of a scope it carries of the scope with a value pushed. -/
theorem TransferPasses.of_push {n : Nat} {m : Nat} {scope : Values Value n} {v : Value}
    {t : CFG.Transfer Value σ Target Target.sig Reg.count} (h : TransferPasses m (scope.push v) t) :
    TransferPasses m scope t := by
  cases t with
  | jump loc =>
    intro r hr hrn hrc hbit
    rw [h r hr (by omega) hrc hbit, Vector.getElem_push_lt hrn]
  | call loc fr =>
    intro r hr hrn hrc hbit
    rw [h r hr (by omega) hrc hbit, Vector.getElem_push_lt hrn]
  | returned o =>
    intro r hr hrn hbit
    rw [h r hr (by omega) hbit, Vector.getElem_push_lt hrn]
  | stuck => trivial

/-- A block that passes the registers of `m` through, run from a scope: the location it jumps or
calls to has, at each position `r < Reg.count` of `m`, the scope's value `r`, and so do the
values it returns, whatever its operations do. -/
theorem Body.passes_eval [PhysicalMemory σ] [WriteGuard σ] (code : CodeMap) {m : Nat} :
    ∀ {n : Nat} (body : Body σ n), Body.passes m body = true →
      ∀ (scope : Values Value n) (store : σ),
        TransferPasses m scope (body.eval (dialect code) scope store)
  | _, .letOp op operands next, hp, scope, store => by
    simp only [Body.passes, Bool.or_eq_true] at hp
    simp only [Block.eval]
    rcases hp with hcut | hp
    · have : (dialect (σ := σ) code).eval op (scope.select operands) store = none :=
        OpOn.eval_of_isCut code hcut _ _
      rw [this]
      trivial
    split
    · rename_i v store' _
      exact (Body.passes_eval code next hp (scope.push v) store').of_push
    · trivial
  | _, .terminate t, hp, scope, store => by
    simp only [Body.passes] at hp
    simp only [Block.eval]
    cases t with
    | br e =>
      obtain ⟨l, args⟩ := e
      intro r hr hrn _ hbit
      exact passesArgs_select hp scope r hr hrn hbit
    | condBr c e₁ e₂ =>
      obtain ⟨l₁, a₁⟩ := e₁
      obtain ⟨l₂, a₂⟩ := e₂
      simp only [Terminator.passes, Bool.and_eq_true] at hp
      simp only [Terminator.eval]
      split
      · intro r hr hrn _ hbit
        exact passesArgs_select hp.1 scope r hr hrn hbit
      · intro r hr hrn _ hbit
        exact passesArgs_select hp.2 scope r hr hrn hbit
    | switchBr i cases | switchCall i cases _ =>
      simp only [Terminator.eval]
      split
      · rename_i e he
        exact fun r hr hrn _ hbit => passesArgs_select
          (List.all_eq_true.mp hp _ (mem_of_lookup_edge he)) scope r hr hrn hbit
      · trivial
    | switch v cases =>
      simp only [Terminator.passes, List.all_eq_true] at hp
      simp only [Terminator.eval]
      split
      · rename_i key edge hfind
        have hc := hp (key, edge) (List.mem_of_find?_eq_some hfind)
        intro r hr hrn _ hbit
        exact passesArgs_select hc scope r hr hrn hbit
      · trivial
    | call e cont =>
      obtain ⟨l, args⟩ := e
      intro r hr hrn _ hbit
      exact passesArgs_select hp scope r hr hrn hbit
    | ret values tag =>
      intro r hr hrn hbit
      exact passesArgs_select hp scope r hr hrn hbit

/-- A function preserves the registers of `m` (module doc): each of its blocks passes them through
(`Body.passes`) and every function it calls or jumps to by name preserves them, the kernel keeping
`ks` (`Body.targetsPreserve`, `keepOf`). -/
def Func.Preserves (fn : Func σ) (m : Nat) (keepOf : Sym → Nat) (ks : Nat) : Prop :=
  ∀ b body, fn.blocks b = some body →
    Body.passes m body = true ∧ Body.targetsPreserve m keepOf ks body = true

/-- A block returns from no activation: it ends in no return, and jumps (or branches) only to blocks
of the same function, so that it is no tail transfer either; a call's frame resumes its own
function; a cut is stuck. Structural, decided by the kernel on a literal body. -/
def Body.neverReturns : {n : Nat} → Body σ n → Bool
  | _, .letOp op _ next => op.isCut || Body.neverReturns next
  | _, .terminate (.br ⟨.local _, _⟩) => true
  | _, .terminate (.condBr _ ⟨.local _, _⟩ ⟨.local _, _⟩) => true
  | _, .terminate (.switchBr _ cases) => cases.all fun c => (c.2.target matches .local _)
  | _, .terminate (.switch _ cases) => cases.all fun c => (c.2.target matches .local _)
  | _, .terminate (.switchCall _ _ _) | _, .terminate (.call _ _) => true
  | _, .terminate _ => false

/-- A function none of whose blocks returns or makes a tail transfer (`Body.neverReturns`): no run
of it returns, so the image's table of preserved registers may give it every register
(`keepOf`), as no caller's continuation is reached from it. -/
def Func.NeverReturns (fn : Func σ) : Prop :=
  ∀ b body, fn.blocks b = some body → Body.neverReturns body = true

/-! ## Deciding it on a table of blocks -/

/-- Every entry of a table satisfies `p`. -/
def Table.all {α : Type} (p : α → Bool) : Table α → Bool
  | .nil => true
  | .node v l r => p v && Table.all p l && Table.all p r

theorem Table.all_get? {α : Type} {p : α → Bool} :
    ∀ {t : Table α}, Table.all p t = true → ∀ {k : Nat} {v : α}, t.get? k = some v → p v = true
  | .nil, _, _, _, h => by simp [Table.get?] at h
  | .node w l r, ha, k, v, h => by
    simp only [Table.all, Bool.and_eq_true] at ha
    cases k with
    | zero =>
      simp only [Table.get?, Option.some.injEq] at h
      exact h ▸ ha.1.1
    | succ k =>
      simp only [Table.get?] at h
      split at h
      · exact Table.all_get? ha.1.2 h
      · exact Table.all_get? ha.2 h

/-- A function whose blocks are a table preserves the registers of `m` if every block of the table
passes them through and its targets preserve them: one Boolean the kernel computes on the
table (`by kernel_decide`, generic in the placement, as the blocks' operations are not read). -/
theorem Func.Preserves.ofTable {fn : Func σ} {m : Nat} {keepOf : Sym → Nat} {ks : Nat}
    (t : Table (Body σ)) (hblocks : ∀ b, fn.blocks b = t.get? b)
    (h : Table.all (fun body =>
      Body.passes m body && Body.targetsPreserve m keepOf ks body) t = true) :
    fn.Preserves m keepOf ks := by
  intro b body hb
  rw [hblocks] at hb
  have := Table.all_get? h hb
  simpa only [Bool.and_eq_true] using this

/-- A function whose blocks are a table returns from no block of it if no block of the table
returns or makes a tail transfer (`by kernel_decide` on the table, at any placement). -/
theorem Func.NeverReturns.ofTable {fn : Func σ} (t : Table (Body σ))
    (hblocks : ∀ b, fn.blocks b = t.get? b) (h : Table.all Body.neverReturns t = true) :
    fn.NeverReturns := by
  intro b body hb
  rw [hblocks] at hb
  exact Table.all_get? h hb

theorem passesFrom_zero {n : Nat} : ∀ (j : Nat) (l : List (Fin n)), passesFrom 0 j l = true
  | _, [] => rfl
  | j, _ :: as => by simp [passesFrom, passesFrom_zero (j + 1) as]

theorem Target.preserves_zero (keepOf : Sym → Nat) (ks : Nat) (tg : Target) :
    tg.preserves 0 keepOf ks = true := by
  cases tg <;> simp [Target.preserves, maskLe]

theorem Body.passes_zero : ∀ {n : Nat} (body : Body σ n), Body.passes 0 body = true
  | _, .letOp _ _ next => by simp [Body.passes, Body.passes_zero next]
  | _, .terminate (.br _) => passesFrom_zero _ _
  | _, .terminate (.condBr _ _ _) => by
    simp [Body.passes, Terminator.passes, passesArgs, passesFrom_zero]
  | _, .terminate (.switch _ _) | _, .terminate (.switchBr _ _)
  | _, .terminate (.switchCall _ _ _) => by
    simp [Body.passes, Terminator.passes, passesArgs, passesFrom_zero]
  | _, .terminate (.call _ _) => passesFrom_zero _ _
  | _, .terminate (.ret _ _) => passesFrom_zero _ _

theorem Body.targetsPreserve_zero (keepOf : Sym → Nat) (ks : Nat) :
    ∀ {n : Nat} (body : Body σ n), Body.targetsPreserve 0 keepOf ks body = true
  | _, .letOp _ _ next => by
    simp [Body.targetsPreserve, Body.targetsPreserve_zero keepOf ks next]
  | _, .terminate (.br e) => Target.preserves_zero keepOf ks e.target
  | _, .terminate (.condBr _ e₁ e₂) => by
    simp [Body.targetsPreserve, Terminator.targetsPreserve, Target.preserves_zero]
  | _, .terminate (.switch _ _) | _, .terminate (.switchBr _ _)
  | _, .terminate (.switchCall _ _ _) => by
    simp [Body.targetsPreserve, Terminator.targetsPreserve, Target.preserves_zero]
  | _, .terminate (.call e _) => Target.preserves_zero keepOf ks e.target
  | _, .terminate (.ret _ _) => rfl

/-- Every function preserves the empty set of registers. -/
theorem Func.Preserves.zero (fn : Func σ) (keepOf : Sym → Nat) (ks : Nat) :
    fn.Preserves 0 keepOf ks :=
  fun _ body _ => ⟨Body.passes_zero body, Body.targetsPreserve_zero keepOf ks body⟩

end X86Proofs.VM
