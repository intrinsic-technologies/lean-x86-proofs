import X86Proofs.VM.Contract

/-!
# Images that run alike: contracts carried to copies

A thread's block step reads an image only through its code map, `fnAt`, and, of each function,
whether it is registered, its blocks and its entry block (`Thread.enter`, `Thread.enterFn`,
`Thread.enterAt`, `Thread.ret`, `Thread.transfer`). Two images that agree on those
(`Image.RunsAs`) have the same block steps (`Thread.blockStep_runsAs`), so the same executions
(`Thread.Exec.runsAs`, `Thread.ExecK.runsAs`), and every contract of one is a contract of the
other (`Satisfies.runsAs`, `SatisfiesK.runsAs`). A function's instruction counts, liveness,
signature, code and placement are not read.

**Copies.** The same function lifted twice, in two binaries, or as a registered library's lift and
as a program's own, can have the same blocks at every placement: its blocks are generic in the
placement (an address the code computes, RIP-relative or a call's target, is the placement's), and
`rfl` on the two literal block tables decides it; it fails when the two lifts differ (another lifter
version, a callee under another name, a call resolved in one and not the other).
`Image.withEntry img f e` is `img` with `f` registered as `e`; when `e`'s function runs as `img`'s
`f` (`Func.RunsAs`), the two images run alike (`Image.RunsAs.withEntry`), so a contract stated for
every image with one lift at `f` (a registered contract, as `__errno_location`'s) holds of an image
with the other (`Satisfies.of_runsAs_entry`): the whole-function postcondition is transported, not
re-proved.
-/

namespace X86Proofs.VM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

variable {σ : Type}

/-- Two functions run alike: the same blocks and the same entry block. -/
def Func.RunsAs (F G : Func σ) : Prop :=
  (∀ b, F.blocks b = G.blocks b) ∧ F.entry = G.entry

theorem Func.RunsAs.refl (F : Func σ) : F.RunsAs F := ⟨fun _ => rfl, rfl⟩

/-- Two optional functions run alike: both absent, or both present and running alike. -/
def Func.OptRunsAs : Option (Func σ) → Option (Func σ) → Prop
  | none, none => True
  | some F, some G => F.RunsAs G
  | _, _ => False

/-- Two images run alike: the same code map and `fnAt`, and each name's function, if any, running
alike. -/
structure Image.RunsAs (img₁ img₂ : Image σ) : Prop where
  code : img₁.code = img₂.code
  fnAt : img₁.fnAt = img₂.fnAt
  func : ∀ f, Func.OptRunsAs (img₁.func f) (img₂.func f)

variable {img₁ img₂ : Image σ}

theorem Thread.enter_runsAs (h : img₁.RunsAs img₂) :
    Thread.enter img₁ = Thread.enter img₂ := by
  funext f b args m stack
  have hf := h.func f
  unfold Thread.enter
  revert hf
  rcases img₁.func f with _ | F <;> rcases img₂.func f with _ | G <;> intro hf
  · rfl
  · exact hf.elim
  · exact hf.elim
  · simp only [hf.1 b]

theorem Thread.enterFn_runsAs (h : img₁.RunsAs img₂) :
    Thread.enterFn img₁ = Thread.enterFn img₂ := by
  funext f args m stack
  have hf := h.func f
  unfold Thread.enterFn
  revert hf
  rcases img₁.func f with _ | F <;> rcases img₂.func f with _ | G <;> intro hf
  · rfl
  · exact hf.elim
  · exact hf.elim
  · simp only [hf.2, Thread.enter_runsAs h]

theorem Thread.enterAt_runsAs (h : img₁.RunsAs img₂) :
    Thread.enterAt img₁ = Thread.enterAt img₂ := by
  funext a args m stack
  unfold Thread.enterAt
  rw [h.fnAt, Thread.enterFn_runsAs h]

theorem Thread.ret_runsAs (h : img₁.RunsAs img₂) : Thread.ret img₁ = Thread.ret img₂ := by
  funext stack o
  unfold Thread.ret
  rw [Thread.enter_runsAs h, Thread.enterAt_runsAs h]

theorem Thread.transfer_runsAs (h : img₁.RunsAs img₂) :
    Thread.transfer img₁ = Thread.transfer img₂ := by
  funext f b stack tr
  unfold Thread.transfer
  rw [Thread.enter_runsAs h, Thread.enterFn_runsAs h, Thread.enterAt_runsAs h,
    Thread.ret_runsAs h]

section Runs

variable [PhysicalMemory σ] [WriteGuard σ]

/-- Images that run alike have the same block steps. -/
theorem Thread.blockStep_runsAs (h : img₁.RunsAs img₂) (t : Thread σ) :
    t.blockStep img₁ = t.blockStep img₂ := by
  have hf := h.func t.fn
  unfold Thread.blockStep
  rw [h.code, Thread.transfer_runsAs h]
  revert hf
  rcases img₁.func t.fn with _ | F <;> rcases img₂.func t.fn with _ | G <;> intro hf
  · rfl
  · exact hf.elim
  · exact hf.elim
  · rfl

/-- An execution in one image is one in an image that runs alike. -/
theorem Thread.Exec.runsAs (h : img₁.RunsAs img₂) {t : Thread σ}
    {o : CFG.Output Value σ Reg.count} (hx : Thread.Exec img₁ t o) : Thread.Exec img₂ t o := by
  induction hx with
  | done hs => exact .done ((Thread.blockStep_runsAs h _).symm.trans hs)
  | next hs _ ih => exact .next ((Thread.blockStep_runsAs h _).symm.trans hs) ih

/-- Every run through the kernel in one image is one in an image that runs alike. -/
theorem Thread.ExecK.runsAs (h : img₁.RunsAs img₂)
    {K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop} {t : Thread σ}
    {P : CFG.Output Value σ Reg.count → Prop} (hx : Thread.ExecK img₁ K t P) :
    Thread.ExecK img₂ K t P := by
  induction hx with
  | done hs hP => exact .done ((Thread.blockStep_runsAs h _).symm.trans hs) hP
  | next hs _ ih => exact .next ((Thread.blockStep_runsAs h _).symm.trans hs) ih
  | kernel hs hK _ ih => exact .kernel ((Thread.blockStep_runsAs h _).symm.trans hs) hK ih

/-- **A contract carried to an image that runs alike.** -/
theorem Satisfies.runsAs (h : img₁.RunsAs img₂) {f : Sym} {S : FnSpec σ}
    (hf : Satisfies img₁ f S) : Satisfies img₂ f S := by
  intro c args m hpre
  obtain ⟨t, o, he, hx, hpost⟩ := hf c args m hpre
  exact ⟨t, o, by rwa [← Thread.enterFn_runsAs h], hx.runsAs h, hpost⟩

/-- The same through the kernel. -/
theorem SatisfiesK.runsAs (h : img₁.RunsAs img₂)
    {K : CFG.Values Value Reg.count → σ → Resume σ → Thread σ → Prop} {f : Sym} {S : FnSpec σ}
    (hf : SatisfiesK img₁ K f S) : SatisfiesK img₂ K f S := by
  intro c args m hpre
  obtain ⟨t, he, hx⟩ := hf c args m hpre
  exact ⟨t, by rwa [← Thread.enterFn_runsAs h], hx.runsAs h⟩

end Runs

/-! ## Replacing a registered function by a copy -/

/-- `img` with `f` registered as `e`. -/
def Image.withEntry (img : Image σ) (f : Sym) (e : Entry σ) : Image σ :=
  { img with entry := fun g => if g = f then some e else img.entry g }

@[simp] theorem Image.withEntry_entry_self (img : Image σ) (f : Sym) (e : Entry σ) :
    (img.withEntry f e).entry f = some e := by
  simp [Image.withEntry]

@[simp] theorem Image.withEntry_code (img : Image σ) (f : Sym) (e : Entry σ) :
    (img.withEntry f e).code = img.code := rfl

/-- `img` with `f`'s function replaced by one that runs alike runs as `img`. -/
theorem Image.RunsAs.withEntry {img : Image σ} {f : Sym} {e₀ e : Entry σ}
    (he₀ : img.entry f = some e₀) (hrun : e.func.RunsAs e₀.func) :
    (img.withEntry f e).RunsAs img where
  code := rfl
  fnAt := rfl
  func g := by
    unfold Image.func Image.withEntry
    by_cases hg : g = f
    · subst hg
      simp only [↓reduceIte, he₀, Option.map_some]
      exact hrun
    · simp only [hg, ↓reduceIte]
      cases img.entry g with
      | none => trivial
      | some e' => exact Func.RunsAs.refl _

/-- **A copy's contract from its original's**: a contract that every image with `L` at `f` (at any
placement) satisfies holds of an image with `L'` at `f`, when `L'` runs as `L` at that placement.
The contract may read the image's code map, which the copy's image shares. -/
theorem Satisfies.of_runsAs_entry [PhysicalMemory σ] [WriteGuard σ] {f : Sym}
    {L L' : LiftedFn σ} {S : CodeMap → FnSpec σ}
    (hL : ∀ (img : Image σ) (π : Placement), img.entry f = some ⟨L, π⟩ →
      Satisfies img f (S img.code))
    {img : Image σ} {π : Placement} (he : img.entry f = some ⟨L', π⟩)
    (hrun : (L.ir π).RunsAs (L'.ir π)) : Satisfies img f (S img.code) := by
  have h := hL (img.withEntry f ⟨L, π⟩) π (Image.withEntry_entry_self _ _ _)
  exact Satisfies.runsAs (Image.RunsAs.withEntry (e := ⟨L, π⟩) he hrun) h

end X86Proofs.VM
