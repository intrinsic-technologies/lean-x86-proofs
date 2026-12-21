import X86Proofs.VM.Reach

/-!
# An image's instructions in lockstep with a machine

A lifted function's certificate is its blocks as instructions in lockstep with a machine `M`
(`InstrMachine`, `Lift/InstrOn.lean`), and an image's certificate is one per registered function,
tied together. From it the machine runs every instruction step of a thread.

- **A block's instructions** (`BlockLockstep M code Reach blockCode is`): each instruction before
  the last an `InstrStepOn` to the next one's boundary, the last an `InstrLast` to `Reach`, of a
  block that stays in user mode (`userEnd`, by `rfl`); or, for a block that ends in the kernel
  (`syscall`, a trap, `rt_sigreturn`: `Target.kernelEnd`), the kernel instruction, with its bytes
  (`Target.kernelBytes`: `0F 05`, or a trap's) and no machine step: the machine's run of it (on a
  process, the task entering the call, or the trap's signal forced) is not an instruction's, and is
  proved once by the machine's own layer.
- **A function's certificate** (`FuncInstrs M code fc π ctx fn`): for each block of `fn` (placed at
  `π` with code `fc`, seeing the image through `ctx`) its instructions (`BlockInstrs`): its body,
  instruction counts, entry register map (its live registers) and instructions' addresses (the
  code's instructions at the placement, `pcs`), in lockstep to
  `ReachedV`, their code in the image's; and the registers live at the function's entry among those
  its signature passes. It is checked on its own.
- **An image's certificate** (`Image.Instrs M img`): each registered function's certificate with
  its view of the image (`ctx f`), and what ties them: a function's symbol for `g` is `g`'s entry
  address (`link`), its view's signature of `g` is `g`'s (`sigs`, `fnSig`), an address `fnAt`
  resolves is a registered function's entry that conforms to the ABI (`fnAt`), and every function
  is placed in the code (`placed`). For an image from a list of entries, it is built from its
  entries' certificates (`Image.ofList.instrs`, `Image.ofList.Cert`), a name's the one listed with
  its entry.
- **Frames the VM pushes** (`StackOk img base ret stack`, `ResumeOk`): a call frame's guard is its
  continuation's address and the registers live there are among those the function returning into
  it fixes (`ret`, then that frame's function's for the frames below); a restorer frame is returned
  into by a function that fixes the ABI's arguments; a signal frame's interrupted thread goes on
  where the VM pushed it; `base` is what the outermost return must fix.
- **The relation** (`ThreadRel G base t s`): the thread and the registers (`ThreadAt`: the thread's
  function is registered and has its block, the instructions left in it are the certificate's from
  the thread's index on and in lockstep, RIP is the next one's address, the registers its map
  names are the values in scope, the frames are ones the VM pushes; none of it reads the store or
  the memory, `ThreadAt.withStore`; it reads of the state RIP, the address of the thread's next
  instruction at its placement, `ThreadAt.rip`, and the registers of the next instruction's map,
  `Image.Instrs.knows`, `ThreadAt.at_knows`, and nothing else, `ThreadAt.of_at`), and
  the machine (the store is the memory, ready at a boundary, the code in memory). `ThreadRetRel` is
  a return's: the tag RIP, the registers `base` fixes, the store, ready. A block's or a function's
  entry is related from its address and its live registers (`ThreadAt.enter`, `.enterFn`,
  `.enterAt`, and `ThreadRel`'s).
- **The step** (`Image.Instrs.step`, `.step_done`, from `.step_outcome`): from `ThreadRel`, an
  instruction step that goes on (or returns with no frame left) is the machine's run of the
  instruction to states related to where it goes, an instruction inside a block by its
  `InstrStepOn`, a block's last by its `InstrLast` and where the transfer goes (`ReachedV.next`,
  `ReachedV.done`). A `kernel` outcome is not this theorem's: `ThreadAt.kernel` gives its
  instruction's boundary and bytes, and `ThreadAt.kernel_resume` that where it goes on is one the
  VM pushes.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

variable {σ : Type}

/-! ## A block's instructions -/

/-- A block whose body is the terminator of a transfer to the kernel by `target`, its instruction's
register map `map`: a call of `.sys` (`syscall`) whose first argument is the value `map` names for
RAX, the number the kernel dispatches on (`ThreadAt.kernel_sys_rax`); a call of `.trap` (a trap);
or a jump to `.sigreturn` (`rt_sigreturn`). -/
def Target.kernelEnd {n : Nat} (map : RegMap) : Target → Body σ n → Bool
  | .sys, .terminate (.call ⟨.sys, args⟩ _) => map.has 0 (args[0]'(by decide)).val
  | .trap, .terminate (.call ⟨.trap, _⟩ _) => true
  | .sigreturn, .terminate (.br ⟨.sigreturn, _⟩) => true
  | _, _ => false

/-- A kernel body that ends in a `syscall` is a call of `.sys` whose first argument is the value
the instruction's map names for RAX (`Target.kernelEnd`). -/
theorem Target.kernelEnd_callsSys {target : Target} {n : Nat} {map : RegMap} {body : Body σ n}
    (h : target.kernelEnd map body = true) (hsys : Body.callsSys body = true) :
    ∃ (a : Vector (Fin n) Reg.count) (cont : CFG.Cont Target Target.sig Reg.count n),
      body = .terminate (.call ⟨.sys, a⟩ cont) ∧ map.has 0 (a[0]'(by decide)).val = true := by
  cases body with
  | letOp => cases target <;> simp [Target.kernelEnd] at h
  | terminate t =>
    cases t with
    | call e cont =>
      obtain ⟨label, a⟩ := e
      cases label <;> cases target <;> simp [Target.kernelEnd, Body.callsSys] at h hsys
      exact ⟨a, cont, rfl, h⟩
    | br e =>
      obtain ⟨label, a⟩ := e
      cases label <;> cases target <;> simp [Target.kernelEnd, Body.callsSys] at h hsys
    | condBr c e₁ e₂ => cases target <;> simp [Target.kernelEnd] at h
    | switchBr i cases | switchCall i cases _ => cases target <;> simp [Target.kernelEnd] at h
    | switch value cases => cases target <;> simp [Target.kernelEnd] at h
    | ret o tag => cases target <;> simp [Target.kernelEnd] at h

/-- The instructions after the first `k` end the block as all of them do: in a `syscall` if it
does. -/
theorem InstrsOn.callsSys_drop {n : Nat} (is : InstrsOn σ Target Target.sig n) (k : Nat) :
    Body.callsSys (is.drop k).2.block = Body.callsSys is.block := by
  induction is generalizing k with
  | last map address bytes left body => cases k <;> rfl
  | cons map address bytes ops rest ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [InstrsOn.drop, InstrsOn.block, Body.callsSys_append]
      exact ih k

/-- The bytes of the instruction that enters the kernel by `target`: `syscall` (`0F 05`) for
`.sys` and `.sigreturn`, `hlt` (`F4`), `ud2` (`0F 0B`) or `int3` (`CC`) for `.trap`. -/
def Target.kernelBytes : Target → List (List UInt8)
  | .sys => [[0x0F, 0x05]]
  | .sigreturn => [[0x0F, 0x05]]
  | .trap => [[0xF4], [0x0F, 0x0B], [0xCC]]
  | _ => []

/-- Whether a transfer is to the kernel: a call of `.sys` or `.trap`, or a jump to `.sigreturn`
(the transfers `Thread.transfer` takes to the kernel). -/
def kernelTransfer : CFG.Transfer Value σ Target Target.sig Reg.count → Bool
  | .call ⟨.sys, _, _⟩ _ => true
  | .call ⟨.trap, _, _⟩ _ => true
  | .jump ⟨.sigreturn, _, _⟩ => true
  | _ => false

/-- Whether a jump to a target stays in user mode: the target is none of `.sys`, `.trap` and
`.sigreturn` (`termUserEnd`'s for a `switch`'s cases). -/
def targetUserEnd : Target → Bool
  | .sys | .trap | .sigreturn => false
  | _ => true

/-- Whether a terminator stays in user mode: it calls neither `.sys` nor `.trap` and branches to
no `.sigreturn`. -/
def termUserEnd {n : Nat} : CFG.Terminator Target Target.sig Reg.count n → Bool
  | .br ⟨.sigreturn, _⟩ => false
  | .condBr _ ⟨.sigreturn, _⟩ _ => false
  | .condBr _ _ ⟨.sigreturn, _⟩ => false
  | .switchBr _ cases => cases.all fun (_, e) => e.target != .sigreturn
  | .switchCall _ cases _ => cases.all fun (_, e) => e.target != .sys && e.target != .trap
  | .switch _ cases => cases.all (fun c => targetUserEnd c.2.target)
  | .call ⟨.sys, _⟩ _ => false
  | .call ⟨.trap, _⟩ _ => false
  | _ => true

/-- Whether a body stays in user mode: its terminator does (`termUserEnd`). A closed computation
on a literal body, `rfl`. -/
def userEnd {n : Nat} : Body σ n → Bool
  | .letOp _ _ next => userEnd next
  | .terminate t => termUserEnd t

/-- A body that stays in user mode transfers to no kernel. -/
theorem kernelTransfer_eval_of_userEnd [PhysicalMemory σ] [WriteGuard σ] {n : Nat}
    {body : Body σ n} (h : userEnd body = true) (code : CodeMap) (regs : CFG.Values Value n)
    (m : σ) : kernelTransfer (body.eval (dialect code) regs m) = false := by
  induction body generalizing m with
  | letOp op operands next ih =>
    simp only [Block.eval]
    simp only [userEnd] at h
    split
    · exact ih h _ _
    · rfl
  | terminate t =>
    simp only [Block.eval]
    simp only [userEnd] at h
    match t, h with
    | .br ⟨label, args⟩, h => cases label <;> first | rfl | exact nomatch h
    | .condBr c ⟨lt, _⟩ ⟨lf, _⟩, h =>
      simp only [Terminator.eval]
      split <;> (cases lt <;> cases lf <;> first | rfl | exact nomatch h)
    | .switchBr i cases, h =>
      simp only [Terminator.eval]
      split
      · rename_i edge he
        have ht := List.all_eq_true.mp h _ (mem_of_lookup_edge he)
        obtain ⟨label, args⟩ := edge
        cases label <;> first | rfl | exact nomatch ht
      · rfl
    | .switchCall i cases cont, h =>
      simp only [Terminator.eval]
      split
      · rename_i edge he
        have ht := List.all_eq_true.mp h _ (mem_of_lookup_edge he)
        obtain ⟨label, args⟩ := edge
        cases label <;> first | rfl | exact nomatch ht
      · rfl
    | .switch value cases, h =>
      simp only [Terminator.eval]
      change cases.all (fun c => targetUserEnd c.2.target) = true at h
      by_cases hnone :
          cases.find? (fun c => (dialect (σ := σ) code).equal regs[c.1] regs[value]) = none
      · rw [hnone]
        rfl
      · obtain ⟨pair, hfind0⟩ := Option.ne_none_iff_exists.mp hnone
        have hfind := hfind0.symm
        rw [hfind]
        rcases pair with ⟨key, edge⟩
        have hmem : (key, edge) ∈ cases := by
          obtain ⟨_, ⟨i, hi, heq, _⟩⟩ := List.find?_eq_some_iff_getElem.mp hfind
          exact List.mem_of_getElem (i := i) (h := hi) heq
        have hall := (List.all_eq_true.mp h) (key, edge) hmem
        rcases edge with ⟨target, arguments⟩
        cases target <;> simp [CFG.Edge.eval, kernelTransfer, targetUserEnd] at hall ⊢
    | .call ⟨label, args⟩ cont, h => cases label <;> first | rfl | exact nomatch h
    | .ret _ _, _ => rfl

/-- A kernel instruction has bytes. -/
theorem Target.ne_nil_of_kernelBytes {target : Target} {bytes : List UInt8}
    (h : bytes ∈ target.kernelBytes) : bytes ≠ [] := by
  rintro rfl
  cases target <;> simp [Target.kernelBytes] at h

section Lockstep

variable [PhysicalMemory σ] [MemoryLayout σ] [WriteGuard σ]

/-- The instructions `is` of a block of a lifted function, of code `blockCode`, in lockstep with
the machine `M`: an instruction before the last is an `InstrStepOn` to the next one's boundary; the
last is an `InstrLast` to states that `Reach` holds of with the block's transfer, or, for a block
that ends in the kernel by `target`, the kernel instruction, with its bytes, and no machine step.
Every instruction has code. -/
inductive BlockLockstep (M : InstrMachine σ) (code : CodeMap)
    (Reach : X86.State σ → CFG.Transfer Value σ Target Target.sig Reg.count → Prop)
    (blockCode : CodeMap) : {n : Nat} → InstrsOn σ Target Target.sig n → Prop where
  /-- The block's last instruction, in lockstep; the block stays in user mode (`userEnd`, by
  `rfl` on a literal body when not given). -/
  | last {n : Nat} {map : RegMap} {address : BitVec 64} {bytes : List UInt8} {left : Nat}
      {body : Body σ n} (last : InstrLast M code blockCode Reach map address bytes body)
      (nonempty : bytes ≠ []) (user : userEnd body = true := by rfl) :
      BlockLockstep M code Reach blockCode (.last map address bytes left body)
  /-- The block's last instruction enters the kernel by `target`: its bytes are the kernel
  instruction's, and the machine's run of it is not an instruction's. -/
  | kernel {n : Nat} {map : RegMap} {address : BitVec 64} {bytes : List UInt8} {left : Nat}
      {body : Body σ n} (target : Target) (kernelEnd : target.kernelEnd map body = true)
      (hbytes : bytes ∈ target.kernelBytes) :
      BlockLockstep M code Reach blockCode (.last map address bytes left body)
  /-- An instruction before the block's last, in lockstep to the next one's boundary. -/
  | cons {n m : Nat} {map : RegMap} {address : BitVec 64} {bytes : List UInt8}
      {ops : Ops (OpOn σ) n m} {rest : InstrsOn σ Target Target.sig m}
      (step : InstrStepOn M code blockCode map address bytes ops rest.map rest.address)
      (nonempty : bytes ≠ []) (lockstep : BlockLockstep M code Reach blockCode rest) :
      BlockLockstep M code Reach blockCode (.cons map address bytes ops rest)

/-- Instructions in lockstep have code. -/
theorem BlockLockstep.code_ne_nil {M : InstrMachine σ} {code blockCode : CodeMap}
    {Reach : X86.State σ → CFG.Transfer Value σ Target Target.sig Reg.count → Prop} {n : Nat}
    {is : InstrsOn σ Target Target.sig n} (h : BlockLockstep M code Reach blockCode is) :
    is.code ≠ [] := by
  cases h with
  | last _ nonempty _ => exact nonempty
  | kernel _ _ hbytes => exact Target.ne_nil_of_kernelBytes hbytes
  | cons _ nonempty _ => exact fun h => nonempty (List.append_eq_nil_iff.mp h).1

/-- Block `b` of the function `fn`, of body `body`, placed at `π` with code `fc` and seeing the
image through `ctx`, as the instructions `is` in lockstep with the machine `M` in a program whose
code is `code`: their body is the block's, their counts the block's instruction counts, their
register map at the entry the block's live registers, their addresses those of the block's
instructions at the placement (`pcs`: instruction `i` of the block is the code's instruction
`fc.firsts.get b + i`; by `rfl` on literals), they are in lockstep to `ReachedV`, and their code
is in `code`. -/
structure BlockInstrs (M : InstrMachine σ) (code : CodeMap) (fc : FuncCode) (π : Placement)
    (ctx : FnCtx) (fn : Func σ) (b : Nat) (body : Body σ)
    (is : InstrsOn σ Target Target.sig Reg.count) : Prop where
  block : is.block = body
  counts : is.counts = fn.counts b
  entry : is.map = entryMap (fn.live b)
  pcs : is.addresses = (List.range is.counts.length).map fun i => π.pc fc (fc.firsts.get b + i)
  lockstep : BlockLockstep M code (ReachedV M code fc π ctx fn)
    (codeRange (π.blockAddr fc b) is.code) is
  code : ∀ x ∈ codeRange (π.blockAddr fc b) is.code, x ∈ code

/-- The first instruction of a block's certificate is at the block's address. -/
theorem BlockInstrs.address {M : InstrMachine σ} {code : CodeMap} {fc : FuncCode} {π : Placement}
    {ctx : FnCtx} {fn : Func σ} {b : Nat} {body : Body σ}
    {is : InstrsOn σ Target Target.sig Reg.count} (h : BlockInstrs M code fc π ctx fn b body is) :
    is.address = π.blockAddr fc b := by
  have h0 := InstrsOn.drop_address h.pcs (k := 0)
    (List.length_pos_iff.mpr is.counts_ne_nil)
  rw [InstrsOn.drop_zero] at h0
  exact h0

/-- A lifted function's certificate: the function `fn`, placed at `π` with code `fc` in a program
whose code is `code`, seeing the image through `ctx`, has each block as instructions in lockstep
with the machine `M` (`instrs`, `BlockInstrs`), and the registers live at its entry are among
those its signature passes. -/
structure FuncInstrs (M : InstrMachine σ) (code : CodeMap) (fc : FuncCode) (π : Placement)
    (ctx : FnCtx) (fn : Func σ) where
  /-- Each block as its instructions. -/
  instrs : Nat → InstrsOn σ Target Target.sig Reg.count
  /-- Each block of the function is its instructions in lockstep. -/
  block : ∀ b body, fn.blocks b = some body → BlockInstrs M code fc π ctx fn b body (instrs b)
  /-- The registers live at the entry are among those the signature passes. -/
  entryLive : maskLe (fn.live fn.entry) fn.sig.args = true

/-- An image's certificate: each registered function's (`fn`), with its view of the image
(`ctx`); each function's symbol for a registered function is that function's entry address
(`link`); a function's view of a registered function's signature is its signature (`sigs`), which
is its blocks' (`fnSig`); an address the image resolves is a registered function's entry address,
and that function conforms to the ABI (`fnAt`); and every registered function is placed in the
image's code (`placed`). -/
structure Image.Instrs (M : InstrMachine σ) (img : Image σ) where
  /-- Each function's view of the image. -/
  ctx : Sym → FnCtx
  /-- Each registered function's certificate. -/
  fn : ∀ f e, img.entry f = some e → FuncInstrs M img.code e.fn.code e.place (ctx f) e.func
  /-- A function's symbol for a registered function is its entry address. -/
  link : ∀ f e g e', img.entry f = some e → img.entry g = some e' → e.place.sym g = e'.addr
  /-- A function's view of a registered function's signature is its signature. -/
  sigs : ∀ f g e', img.entry g = some e' → (ctx f).sigOf g = e'.fn.sig
  /-- A registered function's blocks have its signature. -/
  fnSig : ∀ f e, img.entry f = some e → e.func.sig = e.fn.sig
  /-- An address the image resolves is a registered function's entry, which conforms to the ABI. -/
  fnAt : ∀ a f, img.fnAt a = some f →
    ∃ e, img.entry f = some e ∧ e.addr = a ∧ e.fn.sig.Conforms FnSig.abi
  /-- Every registered function is placed in the image's code. -/
  placed : ∀ f e, img.entry f = some e → e.fn.code.Placed e.place img.code

end Lockstep

/-! ## The certificate of an image from a list of entries

`Image.Instrs` asks, for every name the image registers, its function's certificate, which is data:
a proof cannot pick it by a case analysis on a proposition. For an image given as a list of entries
(`Image.ofList entries code`), `Image.ofList.instrs` builds it from a list of certificates, one per
entry in the entries' order (`Image.ofList.Cert`: the entry, its function's `FuncInstrs`, its
blocks' signature, its placement and its symbol map), checked against the entries once
(`certs.map Cert.entry = entries`, by `rfl` a chunk at a time, `Image.ofList.Cert.map_append`): a
name's certificate is the one listed with its entry, found by the same lookup as the entry
(`lookupBy`), so that no proof compares a name with every other or splits on every entry. The link
map's addresses (`haddr`) and the signatures (`hsigs`) are the image module's `addr_ok` and
`sig_ok`. -/

section OfList

variable [PhysicalMemory σ] [MemoryLayout σ] [WriteGuard σ]

/-- A listed entry with its function's certificate (`FuncInstrs`, at the entry's placement, seeing
the image through `ctx`), its blocks' signature, its placement in the code and its symbol map, the
image's `link`. -/
structure Image.ofList.Cert (M : InstrMachine σ) (code : CodeMap) (ctx : FnCtx)
    (link : Sym → BitVec 64) where
  entry : Entry σ
  instrs : FuncInstrs M code entry.fn.code entry.place ctx entry.func
  sig : entry.func.sig = entry.fn.sig
  placed : entry.fn.code.Placed entry.place code
  sym : entry.place.sym = link

variable {M : InstrMachine σ} {entries : List (Entry σ)} {code : CodeMap} {ctx : FnCtx}
  {link : Sym → BitVec 64} {certs : List (Image.ofList.Cert M code ctx link)}

/-- A list of certificates in chunks is checked against the entries a chunk at a time: the first
chunk's against the first `n` entries, the rest against the others (in a lifted program's root
module, a chunk of at most 32 certificates a `rfl`, so that the elaborator never compares two long
lists). -/
theorem Image.ofList.Cert.map_append {c₁ c₂ : List (Image.ofList.Cert M code ctx link)}
    {l : List (Entry σ)} (n : Nat) (h₁ : c₁.map Image.ofList.Cert.entry = l.take n)
    (h₂ : c₂.map Image.ofList.Cert.entry = l.drop n) :
    (c₁ ++ c₂).map Image.ofList.Cert.entry = l := by
  rw [List.map_append, h₁, h₂, List.take_append_drop]

/-- Two certificate lists whose mapped entries equal `l₁` and `l₂` append to `l₁ ++ l₂` (for
balanced chunked certificate lists on large images). -/
theorem Image.ofList.Cert.map_append_eq {c₁ c₂ : List (Image.ofList.Cert M code ctx link)}
    {l₁ l₂ : List (Entry σ)} (h₁ : c₁.map Image.ofList.Cert.entry = l₁)
    (h₂ : c₂.map Image.ofList.Cert.entry = l₂) :
    (c₁ ++ c₂).map Image.ofList.Cert.entry = l₁ ++ l₂ := by
  rw [List.map_append, h₁, h₂]

/-- A listed entry's certificate: one listed with it. -/
theorem Image.ofList.Cert.exists_of_mem (hcerts : certs.map Image.ofList.Cert.entry = entries)
    {e : Entry σ} (he : e ∈ entries) : ∃ c ∈ certs, c.entry = e := by
  subst hcerts
  exact List.mem_map.mp he

/-- The certificate of an image given as a list of entries, from one certificate per entry, in the
entries' order (`hcerts`), the link map's addresses (`haddr`) and the signatures (`hsigs`): a name's
certificate is the one found with its entry. -/
def Image.ofList.instrs (hnames : Image.ofList.NamesNodup entries)
    (certs : List (Image.ofList.Cert M code ctx link))
    (hcerts : certs.map Image.ofList.Cert.entry = entries)
    (haddr : ∀ e ∈ entries, link e.fn.name = e.addr)
    (hsigs : ∀ e ∈ entries, ctx.sigOf e.fn.name = e.fn.sig) :
    Image.Instrs M (Image.ofList entries code) where
  ctx _ := ctx
  fn f e h :=
    have hfind : (lookupBy (fun c : Image.ofList.Cert M code ctx link => c.entry.fn.name) certs
        f).map Image.ofList.Cert.entry = some e := by
      have h' : lookupBy (fun e : Entry σ => e.fn.name) entries f = some e := h
      rw [← hcerts] at h'
      simpa [lookupBy, List.find?_map, Function.comp_def] using h'
    match lookupBy (fun c : Image.ofList.Cert M code ctx link => c.entry.fn.name) certs f,
      hfind with
    | some c, hf => by
      obtain rfl : c.entry = e := Option.some.inj hf
      exact c.instrs
    | none, hf => absurd hf (by simp)
  link f e g e' he he' := by
    obtain ⟨hm, -⟩ := Image.ofList_entry_eq_some he
    obtain ⟨hm', rfl⟩ := Image.ofList_entry_eq_some he'
    obtain ⟨c, -, rfl⟩ := Image.ofList.Cert.exists_of_mem hcerts hm
    rw [c.sym]
    exact haddr e' hm'
  sigs f g e' h := by
    obtain ⟨hm, rfl⟩ := Image.ofList_entry_eq_some h
    exact hsigs e' hm
  fnSig f e h := by
    obtain ⟨c, -, rfl⟩ := Image.ofList.Cert.exists_of_mem hcerts (Image.ofList_entry_eq_some h).1
    exact c.sig
  fnAt _ _ h := Image.ofList_fnAt_entry hnames h
  placed f e h := by
    obtain ⟨c, -, rfl⟩ := Image.ofList.Cert.exists_of_mem hcerts (Image.ofList_entry_eq_some h).1
    exact c.placed

/-- The certificate of an image from a list of entries with symbol aliases (`aliases`), each alias
pointing to an entry whose link address and signature match its own. -/
def Image.ofList.instrsWithAliases {aliases : List (Sym × Sym)}
    (hnames : Image.ofList.NamesNodup entries)
    (certs : List (Image.ofList.Cert M code ctx link))
    (hcerts : certs.map Image.ofList.Cert.entry = entries)
    (haddr : ∀ e ∈ entries, link e.fn.name = e.addr)
    (hsigs : ∀ e ∈ entries, ctx.sigOf e.fn.name = e.fn.sig)
    (halias_addr : ∀ p ∈ aliases, link p.1 = link p.2)
    (halias_sig : ∀ p ∈ aliases, ctx.sigOf p.1 = ctx.sigOf p.2) :
    Image.Instrs M (Image.ofList entries code aliases) where
  ctx _ := ctx
  fn f e h :=
    let findCert (g : Sym) :=
      lookupBy (fun c : Image.ofList.Cert M code ctx link => c.entry.fn.name) certs g
    have hmap : ∀ g, (findCert g).map Image.ofList.Cert.entry =
        lookupBy (fun e : Entry σ => e.fn.name) entries g := fun g => by
      rw [← hcerts]
      simp [findCert, lookupBy, List.find?_map, Function.comp_def]
    let found :=
      if aliases.isEmpty then findCert f
      else match findCert f with
        | some c => some c
        | none => (lookupBy Prod.fst aliases f).bind fun p => findCert p.2
    have hfind : found.map Image.ofList.Cert.entry = some e := by
      dsimp only [found]
      simp only [Image.ofList] at h
      split at h
      · rename_i he
        simp only [he, ↓reduceIte, hmap, h]
      · rename_i he
        simp only [he]
        cases hf : findCert f with
        | some c =>
          have he1 := hmap f
          rw [hf] at he1
          rw [← he1] at h
          exact h
        | none =>
          have he1 := hmap f
          rw [hf] at he1
          rw [← he1] at h
          cases ha : lookupBy Prod.fst aliases f with
          | none => rw [ha] at h; cases h
          | some p =>
            rw [ha] at h
            simpa [hmap] using h
    match found, hfind with
    | some c, hf => by
      obtain rfl : c.entry = e := Option.some.inj hf
      exact c.instrs
    | none, hf => absurd hf (by simp)
  link f e g e' he he' := by
    obtain ⟨hm, -⟩ := Image.ofList_entry_eq_some_aliases he
    obtain ⟨hm', hname'⟩ := Image.ofList_entry_eq_some_aliases he'
    obtain ⟨c, -, rfl⟩ := Image.ofList.Cert.exists_of_mem hcerts hm
    rw [c.sym]
    rcases hname' with rfl | hal
    · exact haddr e' hm'
    · exact (halias_addr _ hal).trans (haddr e' hm')
  sigs f g e' h := by
    obtain ⟨hm, hname⟩ := Image.ofList_entry_eq_some_aliases h
    rcases hname with rfl | hal
    · exact hsigs e' hm
    · exact (halias_sig _ hal).trans (hsigs e' hm)
  fnSig f e h := by
    obtain ⟨c, -, rfl⟩ := Image.ofList.Cert.exists_of_mem hcerts
      (Image.ofList_entry_eq_some_aliases h).1
    exact c.sig
  fnAt _ _ h := Image.ofList_fnAt_entry hnames h
  placed f e h := by
    obtain ⟨c, -, rfl⟩ := Image.ofList.Cert.exists_of_mem hcerts
      (Image.ofList_entry_eq_some_aliases h).1
    exact c.placed

end OfList

/-! ## Masks -/

/-- A mask whose positions are all set in another is below it. -/
theorem maskLe_of_testBit {m m' : Nat} (h : ∀ i, m.testBit i = true → m'.testBit i = true) :
    maskLe m m' = true := by
  have hand : m &&& m' = m := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_and]
    cases hm : m.testBit i
    · rfl
    · simp [h i hm]
  simp [maskLe, hand]

/-- Masks below one another compose. -/
theorem maskLe_trans {a b c : Nat} (hab : maskLe a b = true) (hbc : maskLe b c = true) :
    maskLe a c = true :=
  maskLe_of_testBit fun i hi => maskLe_spec hbc i (maskLe_spec hab i hi)

/-- The ABI passes every register it returns, and returns every register it passes. -/
theorem FnSig.abi_args_le_ret : maskLe FnSig.abi.args FnSig.abi.ret = true := by
  rw [FnSig.abi_eq]; decide

/-! ## Frames the VM pushes -/

mutual

/-- The frames `stack` are ones the VM pushes, the function returning into the top one fixing the
registers `ret` and the outermost return asked to fix `base`: a call frame's guard is its
continuation's address and the registers live there are among `ret`, the frames below it being
returned into by the frame's function; a restorer frame is returned into by a function that fixes
the ABI's arguments (a handler), and goes on at an ABI function (`fnAt`); a signal frame's
interrupted thread goes on where the VM pushed it (`ResumeOk`). With no frame left, `ret` fixes
`base`. -/
inductive StackOk (img : Image σ) (base : Nat) : Nat → List (Frame σ) → Prop where
  /-- No frame: the outermost return fixes `base`. -/
  | nil {ret : Nat} (hbase : maskLe base ret = true) : StackOk img base ret []
  /-- A call frame of `g`, resuming at its block `k` on a return to `k`'s address. -/
  | call {ret : Nat} {g : Sym} {k : Nat} {guard : Option Value} {rest : List (Frame σ)}
      {e : Entry σ} (he : img.entry g = some e)
      (hguard : guard = some ⟨64, e.place.blockAddr e.fn.code k⟩)
      (hlive : maskLe (e.func.live k) ret = true) (hrest : StackOk img base e.func.sig.ret rest) :
      StackOk img base ret (.call g k guard :: rest)
  /-- A restorer frame, returned into by a function that fixes the ABI's arguments. -/
  | restorer {ret : Nat} {rest : List (Frame σ)} (hargs : maskLe FnSig.abi.args ret = true)
      (hrest : StackOk img base FnSig.abi.ret rest) : StackOk img base ret (.restorer :: rest)
  /-- A signal frame, whose interrupted thread goes on where the VM pushed it. -/
  | signal {ret : Nat} {r : Resume σ} {rest : List (Frame σ)} (hr : ResumeOk img base r)
      (hrest : StackOk img base FnSig.abi.ret rest) : StackOk img base ret (.signal r :: rest)

/-- Where a thread goes on after the kernel is one the VM pushed: after a `syscall` or a trap in a
registered function, its frames are ones the VM pushes; a preempted thread's too; after
`rt_sigreturn`, the interrupted resumption is one. -/
inductive ResumeOk (img : Image σ) (base : Nat) : Resume σ → Prop where
  /-- After a `syscall` or a trap in block `site` of `f`. -/
  | block {f : Sym} {site cont : Nat} {stack : List (Frame σ)} {e : Entry σ}
      (he : img.entry f = some e) (hstack : StackOk img base e.func.sig.ret stack) :
      ResumeOk img base (.block f site cont stack)
  /-- A preempted thread. -/
  | thread {t : Thread σ} {e : Entry σ} (he : img.entry t.fn = some e)
      (hstack : StackOk img base e.func.sig.ret t.stack) : ResumeOk img base (.thread t)
  /-- After `rt_sigreturn`, where a resumption the VM pushed goes on. -/
  | sigreturn {r : Resume σ} (hr : ResumeOk img base r) : ResumeOk img base (.sigreturn r)

end

/-- Frames returned into by a function that fixes more registers are ones the VM pushes too. -/
theorem StackOk.mono {img : Image σ} {base ret ret' : Nat} {stack : List (Frame σ)}
    (h : StackOk img base ret stack) (hle : maskLe ret ret' = true) :
    StackOk img base ret' stack := by
  cases h with
  | nil hbase => exact .nil (maskLe_trans hbase hle)
  | call he hguard hlive hrest => exact .call he hguard (maskLe_trans hlive hle) hrest
  | restorer hargs hrest => exact .restorer (maskLe_trans hargs hle) hrest
  | signal hr hrest => exact .signal hr hrest

/-- The innermost signal frame of frames the VM pushes is where the VM pushed its thread. -/
theorem StackOk.innermostSignal {img : Image σ} {base ret : Nat} {stack : List (Frame σ)}
    (h : StackOk img base ret stack) {r : Resume σ}
    (hr : Frame.innermostSignal stack = some r) : ResumeOk img base r := by
  induction stack generalizing ret with
  | nil => exact nomatch hr
  | cons fr rest ih =>
    cases h with
    | call _ _ _ hrest => exact ih hrest hr
    | restorer _ hrest => exact ih hrest hr
    | signal hr' _ =>
      simp only [Frame.innermostSignal_signal, Option.some.injEq] at hr
      exact hr ▸ hr'

/-- The frames a signal handler `h` is entered over, `[.restorer, .signal r]`, are ones the VM
pushes, for a handler that conforms to the ABI and an interrupted thread the VM pushed. -/
theorem StackOk.handler {img : Image σ} {base : Nat} {e : Entry σ} {r : Resume σ}
    (hc : e.fn.sig.Conforms FnSig.abi) (hsig : e.func.sig = e.fn.sig) (hr : ResumeOk img base r)
    (hbase : maskLe base FnSig.abi.ret = true) :
    StackOk img base e.func.sig.ret [.restorer, .signal r] := by
  refine .restorer ?_ (.signal hr (.nil hbase))
  rw [hsig]
  exact maskLe_trans FnSig.abi_args_le_ret hc.2

/-! ## The relation -/

section Relation

variable [PhysicalMemory σ] [MemoryLayout σ] [WriteGuard σ] {M : InstrMachine σ} {img : Image σ}

/-- The thread `t` is at an instruction boundary of the image and the state `s`'s registers are
related to it, the outermost return asked to fix `base`: its function is registered and has its
block; the instructions left in the block (`is`, of code `blockCode`, in the image's code) are the
certificate's from the thread's index on, what is left of the block's body and of its instruction
counts, in lockstep with `M` to `ReachedV`; RIP is the next instruction's address; the registers
its map names are the values in scope; and the frames are ones the VM pushes. It reads neither the
store nor the memory, nor anything of `s` but RIP and the registers its map names
(`ThreadAt.of_at`). -/
def ThreadAt (G : Image.Instrs M img) (base : Nat) (t : Thread σ) (s : X86.State σ) : Prop :=
  ∃ e, ∃ he : img.entry t.fn = some e, (∃ body, e.func.blocks t.label = some body) ∧
    ∃ (is : InstrsOn σ Target Target.sig t.cursor.size) (blockCode : CodeMap),
      ((G.fn t.fn e he).instrs t.label).drop t.index = ⟨_, is⟩ ∧
      t.cursor.body = is.block ∧ (e.func.counts t.label).drop t.index = is.counts ∧
      BlockLockstep M img.code (ReachedV M img.code e.fn.code e.place (G.ctx t.fn) e.func)
        blockCode is ∧
      s.RIP = is.address ∧ At is.map t.cursor.scope s ∧
      (∀ x ∈ codeRange is.address is.code, x ∈ blockCode) ∧ (∀ x ∈ blockCode, x ∈ img.code) ∧
      StackOk img base e.func.sig.ret t.stack

/-- A thread and the machine state at it: the thread and the registers (`ThreadAt`), the store the memory, the machine ready at
a boundary with the image's code in memory. -/
structure ThreadRel (G : Image.Instrs M img) (base : Nat) (t : Thread σ) (s : X86.State σ) :
    Prop where
  boundary : ThreadAt G base t s
  store : t.cursor.store = s.external
  ready : M.Ready img.code s
  code : CodeIn img.code s

/-- A return with no frame left and the machine after it: the tag is RIP, each register `base`
fixes is the machine's, the store is the memory, the machine is ready at a boundary with the image's
code in memory. -/
structure ThreadRetRel (M : InstrMachine σ) (img : Image σ) (base : Nat)
    (o : CFG.Output Value σ Reg.count) (u : X86.State σ) : Prop where
  rip : o.tag = some ⟨64, u.RIP⟩
  regs : RegsAt base o.values u
  store : o.store = u.external
  ready : M.Ready img.code u
  code : CodeIn img.code u

variable {G : Image.Instrs M img} {base : Nat}

/-- The relation does not read the store. -/
theorem ThreadAt.withStore {t : Thread σ} {s : X86.State σ} (m : σ) :
    ThreadAt G base (t.withStore m) s ↔ ThreadAt G base t s :=
  Iff.rfl

/-- The relation reads of the state only RIP and the registers. -/
theorem ThreadAt.congr {t : Thread σ} {s s' : X86.State σ} (h : ThreadAt G base t s)
    (hrip : s'.RIP = s.RIP) (hregs : ∀ r : Reg, r.read s' = r.read s) :
    ThreadAt G base t s' := by
  obtain ⟨e, he, hblk, is, blockCode, hfrom, hbody, hcounts, hlock, hrip', hat, hbytes, hblock,
    hstack⟩ := h
  exact ⟨e, he, hblk, is, blockCode, hfrom, hbody, hcounts, hlock, hrip.trans hrip',
    hat.of_read_eq fun r => (hregs r), hbytes, hblock, hstack⟩

/-- The register map of a thread's next instruction, as the image's certificate gives it (`[]` for
a thread whose function the image does not register): which value in scope each register the thread
knows is. -/
def Image.Instrs.knows (G : Image.Instrs M img) (t : Thread σ) : RegMap :=
  match h : img.entry t.fn with
  | some e => (((G.fn t.fn e h).instrs t.label).drop t.index).2.map
  | none => []

/-- The register map of a thread of a registered function. -/
theorem Image.Instrs.knows_of (G : Image.Instrs M img) {t : Thread σ} {e : Entry σ}
    (he : img.entry t.fn = some e) :
    G.knows t = (((G.fn t.fn e he).instrs t.label).drop t.index).2.map := by
  unfold Image.Instrs.knows
  split
  · rename_i e' he'
    obtain rfl : e = e' := Option.some.inj (he.symm.trans he')
    rfl
  · rename_i hn
    rw [he] at hn
    exact nomatch hn

/-- At its boundary, the registers a thread knows (`Image.Instrs.knows`) are the values in scope. -/
theorem ThreadAt.at_knows {t : Thread σ} {s : X86.State σ} (h : ThreadAt G base t s) :
    At (G.knows t) t.cursor.scope s := by
  obtain ⟨e, he, -, is, -, hfrom, -, -, -, -, hat, -⟩ := h
  rw [G.knows_of he, congrArg (fun p : Σ m, InstrsOn σ Target Target.sig m => p.2.map) hfrom]
  exact hat

/-- At its boundary, RIP is the address of the thread's next instruction: instruction `t.index` of
its block, at its function's placement. -/
theorem ThreadAt.rip {t : Thread σ} {s : X86.State σ} (h : ThreadAt G base t s) :
    ∃ e, img.entry t.fn = some e ∧
      s.RIP = e.place.pc e.fn.code (e.fn.code.firsts.get t.label + t.index) := by
  obtain ⟨e, he, ⟨body, hb⟩, is, -, hfrom, -, hcounts, -, hrip, -⟩ := h
  have bi := (G.fn t.fn e he).block t.label body hb
  have hk : t.index < ((G.fn t.fn e he).instrs t.label).counts.length := by
    rw [bi.counts]
    have hlen := congrArg List.length hcounts
    have hpos := List.length_pos_iff.mpr is.counts_ne_nil
    simp only [List.length_drop] at hlen
    omega
  refine ⟨e, he, hrip.trans ?_⟩
  rw [← InstrsOn.drop_address bi.pcs hk,
    congrArg (fun p : Σ m, InstrsOn σ Target Target.sig m => p.2.address) hfrom]

/-- The relation depends on the state only through RIP and the registers the thread knows: at its
boundary with `s`, a thread is at its boundary with any state of the same RIP whose registers the
thread knows are the values in scope. -/
theorem ThreadAt.of_at {t : Thread σ} {s s' : X86.State σ} (h : ThreadAt G base t s)
    (hrip : s'.RIP = s.RIP) (hat : At (G.knows t) t.cursor.scope s') : ThreadAt G base t s' := by
  obtain ⟨e, he, hblk, is, blockCode, hfrom, hbody, hcounts, hlock, hrip', -, hbytes, hblock,
    hstack⟩ := h
  refine ⟨e, he, hblk, is, blockCode, hfrom, hbody, hcounts, hlock, hrip.trans hrip', ?_, hbytes,
    hblock, hstack⟩
  rw [G.knows_of he, congrArg (fun p : Σ m, InstrsOn σ Target Target.sig m => p.2.map) hfrom]
    at hat
  exact hat

/-- A thread at the entry of block `k` of a registered function `g`, with the arguments `args`,
is at its boundary for a state whose RIP is the block's address and whose registers live there are
the arguments, under frames the VM pushes. -/
theorem ThreadAt.enter {g : Sym} {e : Entry σ} (he : img.entry g = some e) {k : Nat}
    {args : CFG.Values Value Reg.count} {m : σ} {stack : List (Frame σ)} {t : Thread σ}
    (ht : Thread.enter img g k args m stack = some t) {s : X86.State σ}
    (hrip : s.RIP = e.place.blockAddr e.fn.code k) (hregs : RegsAt (e.func.live k) args s)
    (hstack : StackOk img base e.func.sig.ret stack) : ThreadAt G base t s := by
  obtain ⟨F, body, hF, hb, rfl⟩ := Thread.enter_eq_some ht
  rw [Image.func_of_entry he] at hF
  obtain rfl := Option.some.inj hF
  have bi := (G.fn g e he).block k body hb
  refine ⟨e, he, ⟨body, hb⟩, (G.fn g e he).instrs k,
    codeRange (e.place.blockAddr e.fn.code k) ((G.fn g e he).instrs k).code,
    InstrsOn.drop_zero _, bi.block.symm, bi.counts.symm, bi.lockstep,
    hrip.trans bi.address.symm, ?_, ?_, bi.code, hstack⟩
  · intro i j hij
    rw [bi.entry] at hij
    obtain ⟨rfl, hi, hlive⟩ := mem_entryMap hij
    exact ⟨Reg.slotIndex_lt hi, hregs i hi hlive⟩
  · rw [bi.address]
    exact fun _ h => h

/-- A thread at the entry of a registered function `g` is at its boundary for a state whose RIP is
the function's entry address and whose registers its signature passes are the arguments. -/
theorem ThreadAt.enterFn {g : Sym} {e : Entry σ} (he : img.entry g = some e)
    {args : CFG.Values Value Reg.count} {m : σ} {stack : List (Frame σ)} {t : Thread σ}
    (ht : Thread.enterFn img g args m stack = some t) {s : X86.State σ} (hrip : s.RIP = e.addr)
    (hregs : RegsAt e.func.sig.args args s) (hstack : StackOk img base e.func.sig.ret stack) :
    ThreadAt G base t s := by
  rw [Thread.enterFn_of_func (Image.func_of_entry he)] at ht
  exact ThreadAt.enter he ht hrip (hregs.mono (G.fn g e he).entryLive) hstack

/-- A thread at the entry of the function at address `a` (`fnAt`) is at its boundary for a state
whose RIP is `a` and whose registers the ABI passes are the arguments, under frames the VM pushes
returned into by an ABI function. -/
theorem ThreadAt.enterAt {a : BitVec 64} {args : CFG.Values Value Reg.count} {m : σ}
    {stack : List (Frame σ)} {t : Thread σ} (ht : Thread.enterAt img a args m stack = some t)
    {s : X86.State σ} (hrip : s.RIP = a) (hregs : RegsAt FnSig.abi.args args s)
    (hstack : StackOk img base FnSig.abi.ret stack) : ThreadAt G base t s := by
  unfold Thread.enterAt at ht
  split at ht
  · exact nomatch ht
  · rename_i h hfn
    obtain ⟨e, he, haddr, hc⟩ := G.fnAt a h hfn
    have hsig := G.fnSig h e he
    refine ThreadAt.enterFn he ht (hrip.trans haddr.symm) (hregs.mono ?_) (hstack.mono ?_)
    · rw [hsig]; exact hc.1
    · rw [hsig]; exact hc.2

/-- `ThreadRel` at a block's entry (`ThreadAt.enter`), the store the memory, ready. -/
theorem ThreadRel.enter {g : Sym} {e : Entry σ} (he : img.entry g = some e) {k : Nat}
    {args : CFG.Values Value Reg.count} {m : σ} {stack : List (Frame σ)} {t : Thread σ}
    (ht : Thread.enter img g k args m stack = some t) {s : X86.State σ}
    (hrip : s.RIP = e.place.blockAddr e.fn.code k) (hregs : RegsAt (e.func.live k) args s)
    (hm : m = s.external) (hready : M.Ready img.code s) (hcode : CodeIn img.code s)
    (hstack : StackOk img base e.func.sig.ret stack) : ThreadRel G base t s := by
  have hstore : t.cursor.store = m := by
    obtain ⟨_, _, _, _, rfl⟩ := Thread.enter_eq_some ht
    rfl
  exact ⟨ThreadAt.enter he ht hrip hregs hstack, hstore.trans hm, hready, hcode⟩

/-- `ThreadRel` at a function's entry (`ThreadAt.enterFn`). -/
theorem ThreadRel.enterFn {g : Sym} {e : Entry σ} (he : img.entry g = some e)
    {args : CFG.Values Value Reg.count} {m : σ} {stack : List (Frame σ)} {t : Thread σ}
    (ht : Thread.enterFn img g args m stack = some t) {s : X86.State σ} (hrip : s.RIP = e.addr)
    (hregs : RegsAt e.func.sig.args args s) (hm : m = s.external) (hready : M.Ready img.code s)
    (hcode : CodeIn img.code s) (hstack : StackOk img base e.func.sig.ret stack) :
    ThreadRel G base t s := by
  have hstore : t.cursor.store = m := by
    obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some ht
    rfl
  exact ⟨ThreadAt.enterFn he ht hrip hregs hstack, hstore.trans hm, hready, hcode⟩

/-- `ThreadRel` at the entry of the function at an address (`ThreadAt.enterAt`). -/
theorem ThreadRel.enterAt {a : BitVec 64} {args : CFG.Values Value Reg.count} {m : σ}
    {stack : List (Frame σ)} {t : Thread σ} (ht : Thread.enterAt img a args m stack = some t)
    {s : X86.State σ} (hrip : s.RIP = a) (hregs : RegsAt FnSig.abi.args args s)
    (hm : m = s.external) (hready : M.Ready img.code s) (hcode : CodeIn img.code s)
    (hstack : StackOk img base FnSig.abi.ret stack) : ThreadRel G base t s := by
  have hstore : t.cursor.store = m := by
    unfold Thread.enterAt at ht
    split at ht
    · exact nomatch ht
    · obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some ht
      rfl
  exact ⟨ThreadAt.enterAt ht hrip hregs hstack, hstore.trans hm, hready, hcode⟩

/-! ## Where a block's transfer goes -/

/-- What a transfer of a registered function's block that goes on to a thread gives, from a state
where its target is (`ReachedV`), under frames the VM pushes: the thread is related to the state.
A jump or a call enters the target's block or function, the call pushing a frame the VM pushes; a
return enters the continuation of the frame on top, whose guard is RIP, or the function at the
address a restorer frame's return goes to. -/
theorem ReachedV.next {f : Sym} {e : Entry σ} (he : img.entry f = some e) {b : Nat}
    {stack : List (Frame σ)} (hstack : StackOk img base e.func.sig.ret stack)
    {tr : CFG.Transfer Value σ Target Target.sig Reg.count} {u : X86.State σ}
    (hr : ReachedV M img.code e.fn.code e.place (G.ctx f) e.func u tr) {t' : Thread σ}
    (ht : Thread.transfer img f b stack tr = .next t') : ThreadRel G base t' u := by
  obtain ⟨hready, hcode, hat⟩ := hr
  match tr, hat, ht with
  | .jump ⟨.local b', args, m⟩, ⟨hrip, hregs, hm⟩, ht =>
    rw [Thread.transfer_jump_local, Thread.Outcome.ofOption_eq_next] at ht
    exact ThreadRel.enter he ht hrip hregs hm hready hcode hstack
  | .jump ⟨.fn g, args, m⟩, ⟨hrip, hregs, hm, hret⟩, ht =>
    rw [Thread.transfer_jump_fn, Thread.Outcome.ofOption_eq_next] at ht
    obtain ⟨F, _, hF, _, _⟩ := Thread.enterFn_eq_some ht
    obtain ⟨e', he', -⟩ := Image.func_eq_some hF
    have hsig : (G.ctx f).sigOf g = e'.func.sig := (G.sigs f g e' he').trans (G.fnSig g e' he').symm
    rw [hsig] at hregs hret
    exact ThreadRel.enterFn he' ht (hrip.trans (G.link f e g e' he he')) hregs hm hready hcode
      (hstack.mono hret)
  | .jump ⟨.dyn, args, m⟩, ⟨hrip, hregs, hm, hret⟩, ht =>
    rw [Thread.transfer_jump_dyn, Thread.Outcome.ofOption_eq_next] at ht
    exact ThreadRel.enterAt ht hrip hregs hm hready hcode (hstack.mono hret)
  | .call ⟨.local b', args, m⟩ fr, ⟨hrip, hregs, hm, k, hk, hguard, hlive⟩, ht =>
    rw [Thread.transfer_call_local_of img f b stack b' args m hk,
      Thread.Outcome.ofOption_eq_next] at ht
    exact ThreadRel.enter he ht hrip hregs hm hready hcode (.call he hguard hlive hstack)
  | .call ⟨.fn g, args, m⟩ fr, ⟨hrip, hregs, hm, k, hk, hguard, hlive⟩, ht =>
    rw [Thread.transfer_call_fn_of img f b stack g args m hk,
      Thread.Outcome.ofOption_eq_next] at ht
    obtain ⟨F, _, hF, _, _⟩ := Thread.enterFn_eq_some ht
    obtain ⟨e', he', -⟩ := Image.func_eq_some hF
    have hsig : (G.ctx f).sigOf g = e'.func.sig := (G.sigs f g e' he').trans (G.fnSig g e' he').symm
    rw [hsig] at hregs hlive
    exact ThreadRel.enterFn he' ht (hrip.trans (G.link f e g e' he he')) hregs hm hready hcode
      (.call he hguard hlive hstack)
  | .call ⟨.dyn, args, m⟩ fr, ⟨hrip, hregs, hm, k, hk, hguard, hlive⟩, ht =>
    rw [Thread.transfer_call_dyn_of img f b stack args m hk,
      Thread.Outcome.ofOption_eq_next] at ht
    exact ThreadRel.enterAt ht hrip hregs hm hready hcode (.call he hguard hlive hstack)
  | .returned o, ⟨htag, hregs, hm⟩, ht =>
    rw [Thread.transfer_returned] at ht
    cases hstack with
    | nil => exact nomatch ht
    | call he' hguard hlive hrest =>
      rw [Thread.ret_call] at ht
      split at ht
      · rename_i hacc
        rw [Thread.Outcome.ofOption_eq_next] at ht
        rw [hguard, htag, Frame.accepts_some_some, decide_eq_true_eq] at hacc
        have hrip : u.RIP = _ := (eq_of_heq (Value.mk.inj hacc).2).symm
        exact ThreadRel.enter he' ht hrip (hregs.mono hlive) hm hready hcode hrest
      · exact nomatch ht
    | restorer hargs hrest =>
      rw [Thread.ret_restorer, htag] at ht
      simp only [Thread.Outcome.ofOption_eq_next] at ht
      exact ThreadRel.enterAt ht (by simp [Value.get]) (hregs.mono hargs) hm hready hcode hrest
    | signal => exact nomatch ht

/-- What a transfer of a registered function's block that returns with no frame left gives, from a
state where its target is (`ReachedV`), under frames the VM pushes: the return is related to the
state. -/
theorem ReachedV.done {f : Sym} {e : Entry σ} {b : Nat}
    {stack : List (Frame σ)} (hstack : StackOk img base e.func.sig.ret stack)
    {tr : CFG.Transfer Value σ Target Target.sig Reg.count} {u : X86.State σ}
    (hr : ReachedV M img.code e.fn.code e.place (G.ctx f) e.func u tr)
    {o : CFG.Output Value σ Reg.count} (ht : Thread.transfer img f b stack tr = .done o) :
    ThreadRetRel M img base o u := by
  obtain ⟨rfl, rfl⟩ := Thread.transfer_eq_done ht
  obtain ⟨hready, hcode, htag, hregs, hm⟩ := hr
  cases hstack with
  | nil hbase => exact ⟨htag, hregs.mono hbase, hm, hready, hcode⟩

end Relation

/-! ## The step -/

/-- A kernel body's transfer neither goes on as a thread nor returns: the thread enters the kernel,
or is stuck. -/
theorem Target.kernelEnd_transfer [PhysicalMemory σ] [WriteGuard σ] {target : Target} {n : Nat}
    {map : RegMap} {body : Body σ n} (h : target.kernelEnd map body = true) (code : CodeMap)
    (f : Sym) (b : Nat)
    (stack : List (Frame σ)) (regs : CFG.Values Value n) (m : σ) :
    (∀ t', Thread.transfer img f b stack (body.eval (dialect code) regs m) ≠ .next t') ∧
      ∀ o, Thread.transfer img f b stack (body.eval (dialect code) regs m) ≠ .done o := by
  match target, body, h with
  | .sys, .terminate (.call ⟨.sys, args⟩ cont), _ =>
    show (∀ t', Thread.transfer img f b stack (.call ⟨.sys, _, m⟩ (cont.eval regs)) ≠ .next t') ∧
      ∀ o, Thread.transfer img f b stack (.call ⟨.sys, _, m⟩ (cont.eval regs)) ≠ .done o
    by_cases hk : ∃ k, (cont.eval regs).target = .local k
    · obtain ⟨k, hk⟩ := hk
      rw [Thread.transfer_call_sys_of img f b stack _ m hk]
      exact ⟨nofun, nofun⟩
    · rw [Thread.transfer_call_nonlocal img f b stack _ _ fun k h => hk ⟨k, h⟩]
      exact ⟨nofun, nofun⟩
  | .trap, .terminate (.call ⟨.trap, args⟩ cont), _ =>
    show (∀ t', Thread.transfer img f b stack (.call ⟨.trap, _, m⟩ (cont.eval regs)) ≠ .next t') ∧
      ∀ o, Thread.transfer img f b stack (.call ⟨.trap, _, m⟩ (cont.eval regs)) ≠ .done o
    by_cases hk : ∃ k, (cont.eval regs).target = .local k
    · obtain ⟨k, hk⟩ := hk
      rw [Thread.transfer_call_trap_of img f b stack _ m hk]
      exact ⟨nofun, nofun⟩
    · rw [Thread.transfer_call_nonlocal img f b stack _ _ fun k h => hk ⟨k, h⟩]
      exact ⟨nofun, nofun⟩
  | .sigreturn, .terminate (.br ⟨.sigreturn, args⟩), _ =>
    show (∀ t', Thread.transfer img f b stack (.jump ⟨.sigreturn, _, m⟩) ≠ .next t') ∧
      ∀ o, Thread.transfer img f b stack (.jump ⟨.sigreturn, _, m⟩) ≠ .done o
    rw [Thread.transfer_jump_sigreturn]
    constructor <;> intro _ <;> split <;> simp

section Step

variable [PhysicalMemory σ] [MemoryLayout σ] [WriteGuard σ] {M : InstrMachine σ} {img : Image σ}

/-- Where a thread's instruction step goes and a machine state after it: a thread related to the
state (`ThreadRel`), or a return with no frame left related to it (`ThreadRetRel`); not the kernel,
not stuck. -/
def Thread.Outcome.Rel (G : Image.Instrs M img) (base : Nat) :
    Thread.Outcome σ → X86.State σ → Prop
  | .next t, u => ThreadRel G base t u
  | .done o, u => ThreadRetRel M img base o u
  | _, _ => False

variable {G : Image.Instrs M img} {base : Nat}

/-- **The machine runs a thread's instruction step.** From a state related to a thread whose step
neither enters the kernel nor is stuck, the machine runs one instruction, of code in the image's,
to states related to where the step goes: an instruction inside a block by its `InstrStepOn`, a
block's last by its `InstrLast` and where the block's transfer goes (`ReachedV.next`,
`ReachedV.done`). -/
theorem Image.Instrs.step_outcome (G : Image.Instrs M img) {t : Thread σ} {s : X86.State σ}
    (h : ThreadRel G base t s) (hstuck : t.step img ≠ .stuck)
    (hkernel : ∀ args m r, t.step img ≠ .kernel args m r) :
    ∃ blockCode, (∀ x ∈ blockCode, x ∈ img.code) ∧
      M.Step blockCode s (Thread.Outcome.Rel G base (t.step img)) := by
  obtain ⟨⟨e, he, hblk, is, blockCode, hfrom, hbody, hcounts, hlock, hrip, hat, hbytes, hblock,
    hstack⟩, hstore, hready, hcode⟩ := h
  refine ⟨blockCode, hblock, ?_⟩
  obtain ⟨fn, label, index, ⟨scope, body, store⟩, stack⟩ := t
  have hF : img.func fn = some e.func := Image.func_of_entry he
  dsimp only at hbody hcounts hlock hat hstack hstore
  have start : InstrStart M img.code blockCode is.map is.address is.code scope store s :=
    ⟨hrip, hat, hstore, hready, hcode, hbytes, hblock⟩
  cases hlock with
  | @last _ map address bytes left tail last nonempty =>
    simp only [InstrsOn.block] at hbody
    subst body
    have hlast : ¬ index + 1 < (e.func.counts label).length := by
      have hlen := congrArg List.length hcounts
      simp only [List.length_drop, InstrsOn.counts, List.length_cons, List.length_nil] at hlen
      omega
    rw [Thread.step_last (t := ⟨fn, label, index, ⟨scope, tail, store⟩, stack⟩) hF hlast]
      at hstuck hkernel ⊢
    change Thread.transfer img fn label stack (tail.eval (dialect img.code) scope store) ≠ .stuck
      at hstuck
    change ∀ args m r, Thread.transfer img fn label stack (tail.eval (dialect img.code) scope store)
      ≠ .kernel args m r at hkernel
    change M.Step blockCode s (Thread.Outcome.Rel G base
      (Thread.transfer img fn label stack (tail.eval (dialect img.code) scope store)))
    have htr : tail.eval (dialect img.code) scope store ≠ .stuck := fun h' =>
      hstuck (by rw [h']; rfl)
    refine M.mono (last.run scope store s start htr) fun u hr => ?_
    cases hout : Thread.transfer img fn label stack (tail.eval (dialect img.code) scope store) with
    | next t' => exact ReachedV.next he hstack hr hout
    | done o => exact ReachedV.done hstack hr hout
    | kernel args m r => exact absurd hout (hkernel args m r)
    | stuck => exact absurd hout hstuck
  | @kernel _ map address bytes left tail target hk hbytes' =>
    simp only [InstrsOn.block] at hbody
    subst body
    exfalso
    have hlast : ¬ index + 1 < (e.func.counts label).length := by
      have hlen := congrArg List.length hcounts
      simp only [List.length_drop, InstrsOn.counts, List.length_cons, List.length_nil] at hlen
      omega
    rw [Thread.step_last (t := ⟨fn, label, index, ⟨scope, tail, store⟩, stack⟩) hF hlast]
      at hstuck hkernel
    change Thread.transfer img fn label stack (tail.eval (dialect img.code) scope store) ≠ .stuck
      at hstuck
    change ∀ args m r, Thread.transfer img fn label stack (tail.eval (dialect img.code) scope store)
      ≠ .kernel args m r at hkernel
    obtain ⟨hnext, hdone⟩ := Target.kernelEnd_transfer (img := img) hk img.code fn label stack
      scope store
    cases hout : Thread.transfer img fn label stack (tail.eval (dialect img.code) scope store) with
    | next t' => exact hnext t' hout
    | done o => exact hdone o hout
    | kernel args m r => exact hkernel args m r hout
    | stuck => exact hstuck hout
  | @cons _ m map address bytes ops rest step nonempty lockstep =>
    simp only [InstrsOn.block] at hbody
    subst body
    have hlen := congrArg List.length hcounts
    simp only [List.length_drop, InstrsOn.counts, List.length_cons] at hlen
    have hpos : 0 < rest.counts.length := List.length_pos_iff.mpr rest.counts_ne_nil
    have hlt : index + 1 < (e.func.counts label).length := by omega
    have hcount : (e.func.counts label)[index] = ops.length := by
      have hhead := congrArg List.head? hcounts
      simp only [List.head?_drop, InstrsOn.counts, List.head?_cons] at hhead
      rw [List.getElem?_eq_getElem (by omega)] at hhead
      exact Option.some.inj hhead
    rw [Thread.step_inside (t := ⟨fn, label, index, ⟨scope, ops.append rest.block, store⟩, stack⟩)
      hF hlt] at hstuck hkernel ⊢
    change (match (ops.append rest.block).advance (dialect img.code)
        (e.func.counts label)[index] scope store with
      | some c => Thread.Outcome.next ⟨fn, label, index + 1, c, stack⟩
      | none => .stuck) ≠ .stuck at hstuck
    change M.Step blockCode s (Thread.Outcome.Rel G base (match (ops.append rest.block).advance
        (dialect img.code) (e.func.counts label)[index] scope store with
      | some c => Thread.Outcome.next ⟨fn, label, index + 1, c, stack⟩
      | none => .stuck))
    rw [hcount, Block.advance_append] at hstuck ⊢
    cases heval : ops.eval (dialect img.code) scope store with
    | none => rw [heval] at hstuck; exact absurd rfl hstuck
    | some result =>
      obtain ⟨regs', mem'⟩ := result
      refine M.mono (step.run rest.code scope store s start regs' mem' heval) fun u start' => ?_
      refine ⟨⟨e, he, hblk, rest, blockCode, InstrsOn.drop_succ hfrom, rfl, ?_, lockstep,
        start'.rip, start'.related, start'.bytesIn, start'.blockIn, hstack⟩, start'.store,
        start'.ready, start'.codeIn⟩
      show (e.func.counts label).drop (index + 1) = rest.counts
      have htail := congrArg List.tail hcounts
      simpa [InstrsOn.counts, List.tail_drop] using htail

/-- **The machine runs a thread's instruction step that goes on.** From a state related to a thread
whose instruction step goes on as `t'`, the machine runs one instruction, of code in the image's,
to states related to `t'`. -/
theorem Image.Instrs.step (G : Image.Instrs M img) {t t' : Thread σ} {s : X86.State σ}
    (h : ThreadRel G base t s) (hstep : t.step img = .next t') :
    ∃ blockCode, (∀ x ∈ blockCode, x ∈ img.code) ∧ M.Step blockCode s (ThreadRel G base t') := by
  obtain ⟨blockCode, hin, hrun⟩ := G.step_outcome h (by rw [hstep]; nofun)
    (by rw [hstep]; nofun)
  rw [hstep] at hrun
  exact ⟨blockCode, hin, hrun⟩

/-- **The machine runs a thread's instruction step that returns.** From a state related to a
thread whose instruction step returns `o` with no frame left, the machine runs one instruction, of
code in the image's, to states related to the return. -/
theorem Image.Instrs.step_done (G : Image.Instrs M img) {t : Thread σ} {s : X86.State σ}
    {o : CFG.Output Value σ Reg.count} (h : ThreadRel G base t s) (hstep : t.step img = .done o) :
    ∃ blockCode, (∀ x ∈ blockCode, x ∈ img.code) ∧
      M.Step blockCode s (ThreadRetRel M img base o) := by
  obtain ⟨blockCode, hin, hrun⟩ := G.step_outcome h (by rw [hstep]; nofun)
    (by rw [hstep]; nofun)
  rw [hstep] at hrun
  exact ⟨blockCode, hin, hrun⟩

/-! ## A step to the kernel -/

omit [PhysicalMemory σ] [MemoryLayout σ] [WriteGuard σ] in
/-- A return never enters the kernel. -/
theorem Thread.ret_ne_kernel (stack : List (Frame σ)) (o : CFG.Output Value σ Reg.count)
    {args : CFG.Values Value Reg.count} {m : σ} {r : Resume σ} :
    Thread.ret img stack o ≠ .kernel args m r := by
  match stack with
  | [] => nofun
  | .call g k guard :: rest =>
    rw [Thread.ret_call]
    split <;> simp
  | .restorer :: rest =>
    rw [Thread.ret_restorer]
    split <;> simp
  | .signal _ :: _ => nofun

omit [PhysicalMemory σ] [MemoryLayout σ] [WriteGuard σ] in
/-- A transfer that enters the kernel goes on after a `syscall` or a trap of the block, with the
same frames, or, tagged `.sigreturn`, where the innermost signal frame says (`rt_sigreturn`). -/
theorem Thread.transfer_eq_kernel {f : Sym} {b : Nat} {stack : List (Frame σ)}
    {tr : CFG.Transfer Value σ Target Target.sig Reg.count} {args : CFG.Values Value Reg.count}
    {m : σ} {r : Resume σ} (h : Thread.transfer img f b stack tr = .kernel args m r) :
    (∃ k, r = .block f b k stack) ∨
      ∃ r', r = .sigreturn r' ∧ Frame.innermostSignal stack = some r' := by
  match tr, h with
  | .jump ⟨.local b', _, _⟩, h => exact absurd h Thread.Outcome.ofOption_ne_kernel
  | .jump ⟨.fn g, _, _⟩, h => exact absurd h Thread.Outcome.ofOption_ne_kernel
  | .jump ⟨.dyn, _, _⟩, h => exact absurd h Thread.Outcome.ofOption_ne_kernel
  | .jump ⟨.sys, _, _⟩, h => exact nomatch h
  | .jump ⟨.trap, _, _⟩, h => exact nomatch h
  | .jump ⟨.sigreturn, a, m'⟩, h =>
    rw [Thread.transfer_jump_sigreturn] at h
    split at h
    · rename_i r' hr'
      cases h
      exact .inr ⟨r', rfl, hr'⟩
    · exact nomatch h
  | .call ⟨label, a, m'⟩ ⟨target, kept, arity, guard⟩, h =>
    cases target with
    | «local» k =>
      cases label with
      | «local» b' => exact absurd h Thread.Outcome.ofOption_ne_kernel
      | fn g => exact absurd h Thread.Outcome.ofOption_ne_kernel
      | dyn => exact absurd h Thread.Outcome.ofOption_ne_kernel
      | sys => cases h; exact .inl ⟨k, rfl⟩
      | trap => cases h; exact .inl ⟨k, rfl⟩
      | sigreturn => exact nomatch h
    | _ => cases label <;> exact nomatch h
  | .returned o, h => exact absurd h (Thread.ret_ne_kernel stack o)
  | .stuck, h => exact nomatch h

omit [PhysicalMemory σ] [MemoryLayout σ] [WriteGuard σ] in
/-- A transfer that `Thread.transfer` takes to the kernel is a transfer to the kernel
(`kernelTransfer`). -/
theorem Thread.kernelTransfer_of_transfer {f : Sym} {b : Nat} {stack : List (Frame σ)}
    {tr : CFG.Transfer Value σ Target Target.sig Reg.count} {args : CFG.Values Value Reg.count}
    {m : σ} {r : Resume σ} (h : Thread.transfer img f b stack tr = .kernel args m r) :
    kernelTransfer tr = true := by
  match tr, h with
  | .jump ⟨.local b', _, _⟩, h => exact absurd h Thread.Outcome.ofOption_ne_kernel
  | .jump ⟨.fn g, _, _⟩, h => exact absurd h Thread.Outcome.ofOption_ne_kernel
  | .jump ⟨.dyn, _, _⟩, h => exact absurd h Thread.Outcome.ofOption_ne_kernel
  | .jump ⟨.sys, _, _⟩, h => exact nomatch h
  | .jump ⟨.trap, _, _⟩, h => exact nomatch h
  | .jump ⟨.sigreturn, _, _⟩, _ => rfl
  | .call ⟨label, a, m'⟩ ⟨target, kept, arity, guard⟩, h =>
    cases target with
    | «local» k =>
      cases label with
      | «local» b' => exact absurd h Thread.Outcome.ofOption_ne_kernel
      | fn g => exact absurd h Thread.Outcome.ofOption_ne_kernel
      | dyn => exact absurd h Thread.Outcome.ofOption_ne_kernel
      | sys => rfl
      | trap => rfl
      | sigreturn => exact nomatch h
    | _ => cases label <;> exact nomatch h
  | .returned o, h => exact absurd h (Thread.ret_ne_kernel stack o)
  | .stuck, h => exact nomatch h

omit [MemoryLayout σ] in
/-- An instruction step that enters the kernel is its block's last instruction's: it goes on after
a `syscall` or a trap of the thread's block, with the thread's frames, or, tagged `.sigreturn`,
where the thread's innermost signal frame says (`rt_sigreturn`). -/
theorem Thread.step_eq_kernel {t : Thread σ} {args : CFG.Values Value Reg.count} {m : σ}
    {r : Resume σ} (h : t.step img = .kernel args m r) :
    (∃ k, r = .block t.fn t.label k t.stack) ∨
      ∃ r', r = .sigreturn r' ∧ Frame.innermostSignal t.stack = some r' := by
  obtain ⟨F, hF⟩ := Thread.step_func h (by simp)
  by_cases hlt : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside hF hlt] at h
    split at h <;> exact nomatch h
  · rw [Thread.step_last hF hlt] at h
    exact Thread.transfer_eq_kernel h

omit [MemoryLayout σ] [WriteGuard σ] in
/-- A transfer to a target where a state is (`TransferAt`) does not enter the kernel. -/
theorem TransferAt.not_kernel {fc : FuncCode} {π : Placement} {ctx : FnCtx} {fn : Func σ}
    {u : X86.State σ} {f : Sym} {b : Nat} {stack : List (Frame σ)}
    {tr : CFG.Transfer Value σ Target Target.sig Reg.count} (hat : TransferAt fc π ctx fn u tr)
    {args : CFG.Values Value Reg.count} {m : σ} {r : Resume σ}
    (h : Thread.transfer img f b stack tr = .kernel args m r) : False := by
  match tr, hat, h with
  | .jump ⟨.local b', _, _⟩, _, h => exact Thread.Outcome.ofOption_ne_kernel h
  | .jump ⟨.fn g, _, _⟩, _, h => exact Thread.Outcome.ofOption_ne_kernel h
  | .jump ⟨.dyn, _, _⟩, _, h => exact Thread.Outcome.ofOption_ne_kernel h
  | .call ⟨.local b', a, m'⟩ fr, ⟨_, _, _, k, hk, _⟩, h =>
    rw [Thread.transfer_call_local_of img f b stack b' a m' hk] at h
    exact Thread.Outcome.ofOption_ne_kernel h
  | .call ⟨.fn g, a, m'⟩ fr, ⟨_, _, _, k, hk, _⟩, h =>
    rw [Thread.transfer_call_fn_of img f b stack g a m' hk] at h
    exact Thread.Outcome.ofOption_ne_kernel h
  | .call ⟨.dyn, a, m'⟩ fr, ⟨_, _, _, k, hk, _⟩, h =>
    rw [Thread.transfer_call_dyn_of img f b stack a m' hk] at h
    exact Thread.Outcome.ofOption_ne_kernel h
  | .returned o, _, h => exact Thread.ret_ne_kernel stack o h

variable {G : Image.Instrs M img} {base : Nat}

/-- Where a thread at its boundary goes on after the kernel, when its instruction step enters it,
is one the VM pushed: after the `syscall` or trap, its own frames; after `rt_sigreturn`, its
innermost signal frame's. -/
theorem ThreadAt.kernel_resume {t : Thread σ} {s : X86.State σ} (h : ThreadAt G base t s)
    {args : CFG.Values Value Reg.count} {m : σ} {r : Resume σ}
    (hk : t.step img = .kernel args m r) : ResumeOk img base r := by
  obtain ⟨e, he, -, -, -, -, -, -, -, -, -, -, -, hstack⟩ := h
  rcases Thread.step_eq_kernel hk with ⟨k, rfl⟩ | ⟨r', rfl, hsig⟩
  · exact .block he hstack
  · exact .sigreturn (hstack.innermostSignal hsig)

/-- A successful transfer into the kernel is at a certified kernel terminator. Its opcode and
the terminator's operands come from the same instruction boundary. -/
theorem ThreadAt.kernelEnd {t : Thread σ} {s : X86.State σ} (h : ThreadAt G base t s)
    {args : CFG.Values Value Reg.count} {m : σ} {r : Resume σ}
    (hk : t.step img = .kernel args m r) :
    ∃ (map : RegMap) (target : Target) (bytes : List UInt8),
      target.kernelEnd map t.cursor.body = true ∧ bytes ∈ target.kernelBytes ∧
      ∀ x ∈ codeRange s.RIP bytes, x ∈ img.code := by
  obtain ⟨e, he, -, is, blockCode, -, hbody, hcounts, hlock, hrip, -, hbytes, hblock, -⟩ := h
  obtain ⟨fn, label, index, ⟨scope, body, store⟩, stack⟩ := t
  have hF : img.func fn = some e.func := Image.func_of_entry he
  dsimp only at hbody hcounts hlock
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
  | @kernel _ map address bytes left tail target hk' hbytes' =>
    refine ⟨map,target,bytes,?_,hbytes',fun x hx => hblock x (hbytes x ?_)⟩
    · rw [hbody]
      exact hk'
    · rw [← hrip]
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

/-- **A thread's step to the kernel, at its boundary.** A thread at its boundary whose instruction
step enters the kernel is at the kernel instruction: RIP is its address, and the image's code there
holds its bytes, a `syscall`'s or a trap's (`Target.kernelBytes`). A block whose last instruction
is in lockstep stays in user mode (`BlockLockstep.last`, `userEnd`), so the instructions left are
the kernel instruction (`BlockLockstep.kernel`). -/
theorem ThreadAt.kernel {t : Thread σ} {s : X86.State σ} (h : ThreadAt G base t s)
    {args : CFG.Values Value Reg.count} {m : σ} {r : Resume σ}
    (hk : t.step img = .kernel args m r) :
    ∃ (target : Target) (bytes : List UInt8), bytes ∈ target.kernelBytes ∧
      ∀ x ∈ codeRange s.RIP bytes, x ∈ img.code := by
  obtain ⟨_,target,bytes,_,opcode,code⟩ := h.kernelEnd hk
  exact ⟨target,bytes,opcode,code⟩

/-- A certified kernel terminator takes the same arguments and continuation when its store is
refreshed, passing the refreshed store to the kernel. -/
theorem ThreadAt.kernel_withStore {t : Thread σ} {s : X86.State σ} (h : ThreadAt G base t s)
    {args : CFG.Values Value Reg.count} {m : σ} {r : Resume σ}
    (step : t.step img = .kernel args m r) (k : σ) :
    (t.withStore k).step img = .kernel args k r := by
  obtain ⟨map,target,_,ends,_,_⟩ := h.kernelEnd step
  obtain ⟨F,func⟩ := Thread.step_func step (by simp)
  have last : ¬ t.index + 1 < (F.counts t.label).length := by
    intro inside
    rw [Thread.step_inside func inside] at step
    split at step <;> cases step
  rw [Thread.step_last func last] at step
  rw [Thread.step_last (t := t.withStore k) func last]
  obtain ⟨fn,b,ix,⟨scope,body,store⟩,stack⟩ := t
  change target.kernelEnd map body = true at ends
  change Thread.transfer img fn b stack (body.eval (dialect img.code) scope store) = _ at step
  change Thread.transfer img fn b stack (body.eval (dialect img.code) scope k) = _
  match target, body, ends with
  | .sys, .terminate (.call ⟨.sys,a⟩ cont), _ =>
    change Thread.transfer img fn b stack (.call ⟨.sys,scope.select a,store⟩ (cont.eval scope)) = _ at step
    change Thread.transfer img fn b stack (.call ⟨.sys,scope.select a,k⟩ (cont.eval scope)) = _
    by_cases localCont : ∃ n, (cont.eval scope).target = .local n
    · obtain ⟨n,eq⟩ := localCont
      rw [Thread.transfer_call_sys_of _ _ _ _ _ _ eq] at step ⊢
      injection step with a _ r
      rw [a,r]
    · rw [Thread.transfer_call_nonlocal _ _ _ _ _ _ fun n eq => localCont ⟨n,eq⟩] at step
      cases step
  | .trap, .terminate (.call ⟨.trap,a⟩ cont), _ =>
    change Thread.transfer img fn b stack (.call ⟨.trap,scope.select a,store⟩ (cont.eval scope)) = _ at step
    change Thread.transfer img fn b stack (.call ⟨.trap,scope.select a,k⟩ (cont.eval scope)) = _
    by_cases localCont : ∃ n, (cont.eval scope).target = .local n
    · obtain ⟨n,eq⟩ := localCont
      rw [Thread.transfer_call_trap_of _ _ _ _ _ _ eq] at step ⊢
      injection step with a _ r
      rw [a,r]
    · rw [Thread.transfer_call_nonlocal _ _ _ _ _ _ fun n eq => localCont ⟨n,eq⟩] at step
      cases step
  | .sigreturn, .terminate (.br ⟨.sigreturn,a⟩), _ =>
    change Thread.transfer img fn b stack (.jump ⟨.sigreturn,scope.select a,store⟩) = _ at step
    change Thread.transfer img fn b stack (.jump ⟨.sigreturn,scope.select a,k⟩) = _
    rw [Thread.transfer_jump_sigreturn] at step ⊢
    split at step <;> cases step <;> rfl

/-- **The number at a `syscall`, certified.** A thread at its boundary whose instruction step enters
the kernel at the end of a block that ends in a `syscall` (`Body.callsSys` of what is left of its
body) passes RAX as its first argument, the number the kernel dispatches on: the block's
certificate checks that the call's first argument is the value its instruction's map names for RAX
(`Target.kernelEnd`), and at the boundary each register the map names is the state's (`At`). -/
theorem ThreadAt.kernel_sys_rax {t : Thread σ} {s : X86.State σ} (h : ThreadAt G base t s)
    {args : CFG.Values Value Reg.count} {m : σ} {r : Resume σ}
    (hk : t.step img = .kernel args m r) (hsys : Body.callsSys t.cursor.body = true) :
    args[0]'(by decide) = (Reg.ofIndex 0).read s := by
  obtain ⟨e, he, -, is, blockCode, -, hbody, hcounts, hlock, -, hat, -, -, -⟩ := h
  obtain ⟨fn, label, index, ⟨scope, body, store⟩, stack⟩ := t
  have hF : img.func fn = some e.func := Image.func_of_entry he
  dsimp only at hbody hcounts hlock hat hsys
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
    have hlast : ¬ index + 1 < (e.func.counts label).length := by
      have hlen := congrArg List.length hcounts
      simp only [List.length_drop, InstrsOn.counts, List.length_cons, List.length_nil] at hlen
      omega
    rw [Thread.step_last (t := ⟨fn, label, index, ⟨scope, tail, store⟩, stack⟩) hF hlast] at hk
    change Thread.transfer img fn label stack (tail.eval (dialect img.code) scope store) =
      .kernel args m r at hk
    simp only [InstrsOn.map] at hat
    obtain ⟨a, cont, rfl, hhas⟩ := Target.kernelEnd_callsSys hend hsys
    change Thread.transfer img fn label stack
      (.call ⟨.sys, scope.select a, store⟩ (cont.eval scope)) = .kernel args m r at hk
    by_cases hc : ∃ k, (cont.eval scope).target = .local k
    · obtain ⟨k, hc⟩ := hc
      rw [Thread.transfer_call_sys_of img fn label stack _ store hc] at hk
      cases hk
      obtain ⟨_, hv⟩ := hat 0 _ (RegMap.has_iff.mp hhas)
      simpa only [Values.getElem_select, Fin.getElem_fin] using
        (Reg.slotMatches_of_lt (by decide : 0 < Reg.count)).mp hv
    · rw [Thread.transfer_call_nonlocal img fn label stack _ _ fun k h => hc ⟨k, h⟩] at hk
      exact nomatch hk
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

end Step

end X86Proofs.VM
