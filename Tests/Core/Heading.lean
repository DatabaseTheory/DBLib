/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import DBLib.Core.Heading

/-!
Ordinary-import checks of the heading mathematical API
and its transparent dependent carrier dictionaries.
Public API: none; all fixtures are private.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Generic Clients
------------------------------------------------------------

/- Obtain the domain default through a heading carrier. -/
private def headingDefault {α ι : Type} [Attributes α] [Sorts ι]
    (H : Heading α ι) (δ : ι → Type) [Interpretation δ]
    (a : H.attrs) : H.carrier δ a := default

/- Obtain equality through the derived interpretation. -/
private def headingEqual {α ι : Type} [Attributes α] [Sorts ι]
    (H : Heading α ι) (δ : ι → Type) [Interpretation δ]
    (a : H.attrs) (x y : H.carrier δ a) : Bool := decide (x = y)

/- The derived heading interpretation is registered. -/
example {α ι : Type} [Attributes α] [Sorts ι]
    (H : Heading α ι) (δ : ι → Type) [Interpretation δ] :
    Interpretation (H.carrier δ) := inferInstance

/- Sameness exposes its equality theorem to clients. -/
example {α ι : Type} [Attributes α] [Sorts ι]
    {H K : Heading α ι} (h : Heading.Same H K) : H = K := h.eq

------------------------------------------------------------
-- Generic API Laws
------------------------------------------------------------

section

variable {α ι : Type} [Attributes α] [Sorts ι]

/- Successful lookup supplies attribute membership. -/
example (H : Heading α ι) (a : α) (s : ι)
    (h : H.lookup a = some s) : a ∈ H.attrs :=
  ((Heading.lookup_eq_some_iff H a s).mp h).choose

/- Projection preserves lookups on selected attributes. -/
example (H : Heading α ι) (A : Finset α) (hAH : A ⊆ H.attrs)
    (a : α) (h : a ∈ A) : (H.project A hAH).lookup a = H.lookup a := by
  rw [Heading.lookup_project, ite_eq_left h]

/- Lookup laws characterize the empty projection. -/
example (H : Heading α ι) :
    H.project ∅ (Finset.empty_subset _) = Heading.empty := by
  apply Heading.eq_of_lookup_eq
  intro a
  rw [Heading.lookup_project, ite_eq_right (Finset.notMem_empty a),
    Heading.lookup_empty]

/- Sameness composition and symmetry support equality. -/
example {H K H₁ : Heading α ι} (hHK : Heading.Same H K)
    (hH₁K : Heading.Same H₁ K) : H = H₁ :=
  (hHK.trans hH₁K.symm).eq

/- Compatibility evidence supports symmetry directly. -/
example {H K : Heading α ι} (h : Heading.Compatible H K) :
    Heading.Compatible K H := h.symm

/- Renaming replaces the source in the attribute set. -/
example (H : Heading α ι) {source target : α}
    (hSource : source ∈ H.attrs)
    (hTarget : target ∉ H.attrs) :
    (H.rename hSource hTarget).attrs =
      insert target (H.attrs.erase source) :=
  Heading.rename_attrs H hSource hTarget

/- Membership distinguishes target and retained names. -/
example (H : Heading α ι) {source target : α}
    (hSource : source ∈ H.attrs) (hTarget : target ∉ H.attrs) (a : α) :
    a ∈ (H.rename hSource hTarget).attrs ↔
      a = target ∨ (a ≠ source ∧ a ∈ H.attrs) :=
  Heading.mem_rename H hSource hTarget a

/- Renaming implementation helpers are not public names. -/
example : True := by
  fail_if_success have := @Heading.renamedAttrs
  fail_if_success have := @Heading.renameInput
  fail_if_success have := @Heading.mem_renamedAttrs
  fail_if_success have := @Heading.renameInput_target
  fail_if_success have := @Heading.renameInput_of_ne
  exact True.intro

/- Renaming transfers the original lookup to its target. -/
example (H : Heading α ι) {source target : α}
    (hSource : source ∈ H.attrs) (hTarget : target ∉ H.attrs) :
    (H.rename hSource hTarget).lookup target = H.lookup source := by
  rw [Heading.lookup_rename_target, Heading.lookup_of_mem H source hSource]

/- Compatible joins preserve right-hand lookup results. -/
example (H K : Heading α ι) (h : Heading.Compatible H K)
    (a : α) (hMem : a ∈ K.attrs) :
    (H.join K).lookup a = some (K.sort ⟨a, hMem⟩) := by
  rw [Heading.lookup_join_of_mem_right H K h hMem,
    Heading.lookup_of_mem K a hMem]

end

------------------------------------------------------------
-- Concrete Headings
------------------------------------------------------------

/- Attributes need equality, not an ambient enumeration. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- Boolean labels provide two syntactic sorts. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- Both sorts deliberately share their Lean carrier. -/
private abbrev testCarrier (_ : Bool) : Type := Nat

/- Sort-specific defaults reveal the chosen dictionary. -/
local instance : Interpretation testCarrier where
  domain s :=
    { inhabited := ⟨if s then 37 else 11⟩
      decEq := inferInstanceAs (DecidableEq Nat) }

/- The left heading gives attribute one the true sort. -/
private abbrev leftHeading : Heading Nat Bool where
  attrs := {0, 1}
  sort a := a.val == 1

------------------------------------------------------------
-- Kernel Computation
------------------------------------------------------------

/- Carrier interpretation follows the false-sort field. -/
example : headingDefault leftHeading testCarrier ⟨0, by decide⟩ = 11 := by
  decide

/- Carrier interpretation follows the true-sort field. -/
example : headingDefault leftHeading testCarrier ⟨1, by decide⟩ = 37 := by
  decide

/- Derived carrier equality accepts equal values. -/
example : headingEqual leftHeading testCarrier ⟨1, by decide⟩ 3 3 = true := by
  decide

/- Derived carrier equality rejects unequal values. -/
example : headingEqual leftHeading testCarrier ⟨0, by decide⟩ 3 4 = false := by
  decide

/- Projection onto no attributes gives an empty heading. -/
example : (leftHeading.project ∅ (by decide)).attrs = ∅ := by decide

/- Lookup reasoning uses the observation's public law. -/
example : leftHeading.lookup 1 = some true := by
  exact Heading.lookup_of_mem leftHeading 1 (by decide)

/- Absence reasoning uses the corresponding public law. -/
example : leftHeading.lookup 2 = none := by
  exact Heading.lookup_of_not_mem leftHeading 2 (by decide)
