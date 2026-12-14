/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Theory.RelCalc.Quantifiers

/-!
Ordinary-import checks for finite quantifier blocks.
Coverage includes empty domains, repeated binders,
unused variables, and distinct sorts sharing a name.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Syntax and Typing
------------------------------------------------------------

section

open RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/- The first listed variable is the outermost binder. -/
example (x y : SortedVar ι) (φ : RawFormula Rel α ι δ) :
    RawFormula.existsMany [x, y] φ = .exists x (.exists y φ) := rfl

/- Universal blocks use the same nesting convention. -/
example (x y : SortedVar ι) (φ : RawFormula Rel α ι δ) :
    RawFormula.forallMany [x, y] φ = .forall x (.forall y φ) := rfl

/- Quantifier blocks preserve schema typing. -/
example (xs : List (SortedVar ι)) (φ : RawFormula Rel α ι δ)
    (hφ : φ.WellFormed Γ) :
    (RawFormula.existsMany xs φ).WellFormed Γ ∧
      (RawFormula.forallMany xs φ).WellFormed Γ :=
  ⟨hφ.existsMany xs, hφ.forallMany xs⟩

/- Both kinds of blocks remove exactly the bound names. -/
example (xs : List (SortedVar ι)) (φ : RawFormula Rel α ι δ) :
    (RawFormula.existsMany xs φ).freeVars = φ.freeVars \ xs.toFinset ∧
      (RawFormula.forallMany xs φ).freeVars = φ.freeVars \ xs.toFinset :=
  ⟨RawFormula.freeVars_existsMany xs φ,
    RawFormula.freeVars_forallMany xs φ⟩

/- Quantification preserves whole-query constants. -/
example (xs : List (SortedVar ι)) (φ : RawFormula Rel α ι δ) :
    (RawFormula.existsMany xs φ).constants = φ.constants ∧
      (RawFormula.forallMany xs φ).constants = φ.constants :=
  ⟨RawFormula.constants_existsMany xs φ,
    RawFormula.constants_forallMany xs φ⟩

end

------------------------------------------------------------
-- Fixed Arbitrary Domains
------------------------------------------------------------

section

open RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Empty blocks leave satisfaction unchanged. -/
example (φ : RawFormula Rel α ι δ) (Q : (s : ι) → Set (δ s))
    (I : Instance Γ δ) (σ : Assignment δ) :
    (RawFormula.existsMany [] φ).Sat Q I σ ↔ φ.Sat Q I σ := Iff.rfl

/- One empty bound domain blocks existential witnesses. -/
example (xs : List (SortedVar ι)) (x : SortedVar ι) (hx : x ∈ xs)
    (φ : RawFormula Rel α ι δ) (Q : (s : ι) → Set (δ s))
    (hEmpty : Q x.sort = ∅) (I : Instance Γ δ) (σ : Assignment δ) :
    ¬(RawFormula.existsMany xs φ).Sat Q I σ := by
  rw [RawFormula.sat_existsMany]
  rintro ⟨σ', _, hRange, _⟩
  have hMem := hRange x hx
  rw [hEmpty] at hMem
  exact hMem

/- One empty bound domain makes universal blocks true. -/
example (xs : List (SortedVar ι)) (x : SortedVar ι) (hx : x ∈ xs)
    (φ : RawFormula Rel α ι δ) (Q : (s : ι) → Set (δ s))
    (hEmpty : Q x.sort = ∅) (I : Instance Γ δ) (σ : Assignment δ) :
    (RawFormula.forallMany xs φ).Sat Q I σ := by
  rw [RawFormula.sat_forallMany]
  intro σ' _ hRange
  have hMem := hRange x hx
  rw [hEmpty] at hMem
  exact False.elim hMem

/- An unused repeated binder still needs a witness. -/
example (x : SortedVar ι) (I : Instance Γ δ) (σ : Assignment δ) :
    ¬(RawFormula.existsMany [x, x] .top).Sat (fun _ => ∅) I σ := by
  rw [RawFormula.sat_existsMany]
  rintro ⟨σ', _, hRange, _⟩
  exact hRange x List.mem_cons_self

/- Repeated binders admit the same final witness value. -/
example (x : SortedVar ι) (d : δ x.sort)
    (Q : (s : ι) → Set (δ s)) (hd : d ∈ Q x.sort)
    (I : Instance Γ δ) (σ : Assignment δ) :
    (RawFormula.existsMany [x, x]
      (.eq (.var x) (.const ⟨x.sort, d⟩))).Sat Q I σ := by
  rw [RawFormula.sat_existsMany]
  refine ⟨σ.update x d, ?_, ?_, ?_⟩
  · intro y hy
    apply Assignment.update_ne
    intro hEqual
    subst y
    exact hy List.mem_cons_self
  · intro y hy
    have hEqual : y = x := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false,
        or_self] using hy
    subst y
    rw [Assignment.update_same]
    exact hd
  · rw [RawFormula.sat_eq, Term.value_var, Term.value_const,
      Assignment.update_same]

/- Universal blocks preserve reflexive equality. -/
example (xs : List (SortedVar ι)) (x : SortedVar ι)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ) (σ : Assignment δ) :
    (RawFormula.forallMany xs (.eq (.var x) (.var x))).Sat Q I σ := by
  rw [RawFormula.sat_forallMany]
  intro σ' _ _
  rw [RawFormula.sat_eq]

end

------------------------------------------------------------
-- Concrete Structural Computation
------------------------------------------------------------

section

open RelCalc

/- Boolean sorts distinguish same-named variables. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- Repeated bindings leave the other sort's name free. -/
example : (RawFormula.existsMany [⟨0, false⟩, ⟨0, false⟩]
      (.eq (.var ⟨0, false⟩) (.var ⟨0, true⟩)) :
        RawFormula Unit Unit Bool (fun _ => Nat)).freeVars =
    {⟨0, true⟩} := by decide

/- A mixed-sort universal block closes both variables. -/
example : (RawFormula.forallMany [⟨0, false⟩, ⟨0, true⟩]
      (.eq (.var ⟨0, false⟩) (.var ⟨0, true⟩)) :
        RawFormula Unit Unit Bool (fun _ => Nat)).freeVars = ∅ := by decide

/- Structural binding does not remove stored constants. -/
example : (RawFormula.existsMany [⟨0, false⟩, ⟨0, true⟩]
      (.eq (.var ⟨0, false⟩) (.const ⟨false, 7⟩)) :
        RawFormula Unit Unit Bool (fun _ => Nat)).constants =
    [⟨false, 7⟩] := by decide

end
