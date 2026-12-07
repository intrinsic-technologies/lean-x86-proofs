import X86Proofs.Refine.Atom
import X86Proofs.Lift.Lemma.Reg

/-!
# Atoms: lemmas

What `x86_refine` (`VM/Refine/Tactic.lean`) reads atoms (`Refine/Atom.lean`) with:

- **Atoms** (simp set `refine_layout`): each atom's meaning (`holds_reg`, `holds_low`, …) and a
  list's (`all_nil`, `all_cons`); an appended list's (`Atom.all_append`).
- **Registers as variables.** `args_eq_vars`: a lifted location's registers (`Reg.count` of them)
  as a literal of variables, which `x86_refine` substitutes the layout's register atoms into
  (`args_cases`); `declare_args_cases` writes both for the current count.
-/

namespace X86Proofs.Refine

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift Prelude

variable {code : CodeMap}

/-! ### Atoms -/

section Holds

variable (code : CodeMap) (args : Values Value Reg.count) (mem : Ram)

@[refine_layout] theorem holds_reg (r : Fin Reg.count) (v : Value) :
    (Atom.reg r v).Holds code args mem = (args[r] = v) := rfl
@[refine_layout] theorem holds_low (r : Fin Reg.count) (w : Nat) (v : BitVec w) :
    (Atom.low r w v).Holds code args mem = (args[r].get w = v) := rfl
@[refine_layout] theorem holds_mem (a : BitVec 64) (w : Nat) (v : BitVec w) :
    (Atom.mem a w v).Holds code args mem = (memLoad mem a w = v) := rfl
@[refine_layout] theorem holds_words (a : BitVec 64) (w : Nat) {n : Nat}
    (vs : Vector (BitVec w) n) : (Atom.words a w vs).Holds code args mem = WordsAt mem a w vs := rfl
@[refine_layout] theorem holds_readable (a : BitVec 64) (len : Nat) :
    (Atom.readable a len).Holds code args mem = Readable mem a len := rfl
@[refine_layout] theorem holds_writable (a : BitVec 64) (len : Nat) :
    (Atom.writable a len).Holds code args mem = Writable code mem a len := rfl
@[refine_layout] theorem holds_fact (p : Prop) : (Atom.fact p).Holds code args mem = p := rfl
@[refine_layout] theorem holds_readOnly (s : ImageSection) :
    (Atom.readOnly s).Holds code args mem = ReadOnlyAt s code mem := rfl
@[refine_layout] theorem holds_field (F : Field) :
    (Atom.field F).Holds code args mem = F.holds mem := rfl
@[refine_layout] theorem all_nil : Atom.All code args mem [] = True := rfl
@[refine_layout] theorem all_cons (a : Atom) (as : List Atom) :
    Atom.All code args mem (a :: as) = (a.Holds code args mem ∧ Atom.All code args mem as) := rfl

end Holds

/-- The atoms of an appended list: each part's. -/
theorem Atom.all_append {args : Values Value Reg.count} {mem : Ram} :
    ∀ as bs : List Atom, Atom.All code args mem (as ++ bs) ↔
      Atom.All code args mem as ∧ Atom.All code args mem bs
  | [], _ => by simp [Atom.All]
  | a :: as, bs => by
    simp only [List.cons_append, Atom.All, Atom.all_append as bs, and_assoc]

attribute [refine_layout] Atom.gpr Atom.bytes List.cons_append List.nil_append List.append_nil

/-! ### Registers as variables

`args_eq_vars` and `args_cases` have one variable per register of the lifted IR (`Reg.count`), so
`declare_args_cases` writes them for the count Lean computes: adding a register needs no change
here. -/

set_option hygiene false in
open Lean Elab Command in
/-- Declares `args_eq_vars` and `args_cases`, with the variables `a0`, `a1`, … of a lifted
location's `Reg.count` registers. -/
local elab "declare_args_cases" : command => do
  let as : Array Ident :=
    (List.range Reg.count).toArray.map fun i => mkIdent (Name.mkSimple s!"a{i}")
  let lit ← as.foldrM (fun a acc => `($a :: $acc)) (← `([]))
  let terms : Array Term := as.map fun a => a
  let witness := terms.push (← `(rfl))
  let eqVars ← as.foldrM (fun a acc => `(∃ $a:ident : Value, $acc))
    (← `(v = ⟨($lit).toArray, rfl⟩))
  let hType ← as.foldrM (fun a acc => `(∀ $a:ident : Value, $acc))
    (← `(motive ⟨($lit).toArray, rfl⟩))
  let happ := Syntax.mkApp (mkIdent `h) terms
  elabCommand (← `(
    /-- A vector of a lifted location's registers as a literal of variables (a list of `::`, which
    a list literal of this length is not: it elaborates to a chain of `have`s). -/
    theorem args_eq_vars (v : Vector Value Reg.count) : $eqVars := by
      obtain ⟨⟨l⟩, hl⟩ := v
      match l, hl with
      | $lit, _ => exact ⟨$[$witness],*⟩))
  elabCommand (← `(
    /-- Cases on a lifted location's registers: a literal of variables (`x86_refine` substitutes
    the layout's register atoms into it). -/
    @[elab_as_elim] theorem args_cases {motive : Vector Value Reg.count → Prop} (h : $hType)
        (v : Vector Value Reg.count) : motive v := by
      obtain ⟨⟨l⟩, hl⟩ := v
      match l, hl with
      | $lit, _ => exact $happ))

declare_args_cases

end X86Proofs.Refine
