/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import DBLib.RelCalc.Satisfaction

/-!
Finite quantifier blocks bind sorted variables in list
order, with the first variable outermost. Repetitions
retain ordinary shadowing; no binder is discarded.

Their semantics varies listed variables within the fixed
quantifier domains and leaves all other values unchanged.

Key declarations:

* `RelCalc.RawFormula.existsMany`
* `RelCalc.RawFormula.forallMany`
* `RelCalc.RawFormula.sat_existsMany`
* `RelCalc.RawFormula.sat_forallMany`
-/

------------------------------------------------------------
-- Quantifier Blocks
------------------------------------------------------------

namespace RelCalc.RawFormula

variable {Rel α ι : Type} {δ : ι → Type}

/--
Existentially bind the listed variables, outermost first.
-/
@[expose] public def existsMany (xs : List (SortedVar ι))
    (φ : RawFormula Rel α ι δ) : RawFormula Rel α ι δ :=
  xs.foldr RawFormula.exists φ

/--
Universally bind the listed variables, outermost first.
-/
@[expose] public def forallMany (xs : List (SortedVar ι))
    (φ : RawFormula Rel α ι δ) : RawFormula Rel α ι δ :=
  xs.foldr RawFormula.forall φ

/-- Existential binding removes the listed free names. -/
public theorem freeVars_existsMany [Sorts ι]
    (xs : List (SortedVar ι)) (φ : RawFormula Rel α ι δ) :
    (existsMany xs φ).freeVars = φ.freeVars \ xs.toFinset := by
  induction xs with
  | nil => simp only [existsMany, List.foldr_nil, List.toFinset_nil,
      Finset.sdiff_empty]
  | cons x xs ih =>
    change (existsMany xs φ).freeVars.erase x = _
    rw [ih, List.toFinset_cons, Finset.sdiff_insert]

/-- Universal binding removes the listed free names. -/
public theorem freeVars_forallMany [Sorts ι]
    (xs : List (SortedVar ι)) (φ : RawFormula Rel α ι δ) :
    (forallMany xs φ).freeVars = φ.freeVars \ xs.toFinset := by
  induction xs with
  | nil => simp only [forallMany, List.foldr_nil, List.toFinset_nil,
      Finset.sdiff_empty]
  | cons x xs ih =>
    change (forallMany xs φ).freeVars.erase x = _
    rw [ih, List.toFinset_cons, Finset.sdiff_insert]

/-- Existential blocks preserve all formula constants. -/
public theorem constants_existsMany (xs : List (SortedVar ι))
    (φ : RawFormula Rel α ι δ) :
    (existsMany xs φ).constants = φ.constants := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Universal blocks preserve all formula constants. -/
public theorem constants_forallMany (xs : List (SortedVar ι))
    (φ : RawFormula Rel α ι δ) :
    (forallMany xs φ).constants = φ.constants := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

end RelCalc.RawFormula

------------------------------------------------------------
-- Well-Formedness
------------------------------------------------------------

namespace RelCalc.RawFormula.WellFormed

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/-- Existential blocks preserve the body's typing. -/
public theorem existsMany {φ : RawFormula Rel α ι δ}
    (hφ : φ.WellFormed Γ) (xs : List (SortedVar ι)) :
    (RawFormula.existsMany xs φ).WellFormed Γ := by
  induction xs with
  | nil => exact hφ
  | cons x _ ih => exact .exists x ih

/-- Universal blocks preserve the body's typing. -/
public theorem forallMany {φ : RawFormula Rel α ι δ}
    (hφ : φ.WellFormed Γ) (xs : List (SortedVar ι)) :
    (RawFormula.forallMany xs φ).WellFormed Γ := by
  induction xs with
  | nil => exact hφ
  | cons x _ ih => exact .forall x ih

end RelCalc.RawFormula.WellFormed

------------------------------------------------------------
-- Satisfaction
------------------------------------------------------------

namespace RelCalc.RawFormula

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Split a finite assignment variation at its first name. -/
omit [RelationNames Rel] [Attributes α] [Interpretation δ] in
private theorem assignment_block_cons
    (Q : (s : ι) → Set (δ s)) (x : SortedVar ι)
    (xs : List (SortedVar ι)) (σ σ' : Assignment δ) :
    ((∀ y, y ∉ x :: xs → σ' y = σ y) ∧
      (∀ y ∈ x :: xs, σ' y ∈ Q y.sort)) ↔
    ∃ d ∈ Q x.sort,
      (∀ y, y ∉ xs → σ' y = σ.update x d y) ∧
      (∀ y ∈ xs, σ' y ∈ Q y.sort) := by
  constructor
  · rintro ⟨hAgree, hRange⟩
    refine ⟨σ' x, hRange x (List.mem_cons_self), ?_, ?_⟩
    · intro y hy
      by_cases hxy : y = x
      · subst y
        exact (Assignment.update_same σ x (σ' x)).symm
      · rw [Assignment.update_ne _ _ hxy]
        exact hAgree y (by
          simpa only [List.mem_cons, not_or] using And.intro hxy hy)
    · intro y hy
      exact hRange y (List.mem_cons_of_mem x hy)
  · rintro ⟨d, hd, hAgree, hRange⟩
    constructor
    · intro y hy
      have hxy : y ≠ x := fun h => hy (h ▸ List.mem_cons_self)
      have hTail : y ∉ xs := fun h => hy (List.mem_cons_of_mem x h)
      exact (hAgree y hTail).trans (Assignment.update_ne σ d hxy)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hTail
      · by_cases hy : y ∈ xs
        · exact hRange y hy
        · rw [hAgree y hy, Assignment.update_same]
          exact hd
      · exact hRange y hTail

/--
Existential blocks choose values in `Q` for their names,
preserving the assignment outside the block.
-/
public theorem sat_existsMany (xs : List (SortedVar ι))
    (φ : RawFormula Rel α ι δ) (Q : (s : ι) → Set (δ s))
    (I : Instance Γ δ) (σ : Assignment δ) :
    (existsMany xs φ).Sat Q I σ ↔
      ∃ σ' : Assignment δ,
        (∀ x, x ∉ xs → σ' x = σ x) ∧
        (∀ x ∈ xs, σ' x ∈ Q x.sort) ∧ φ.Sat Q I σ' := by
  induction xs generalizing σ with
  | nil =>
    constructor
    · intro hSat
      exact ⟨σ, fun _ _ => rfl,
        fun _ h => False.elim (List.not_mem_nil h), hSat⟩
    · rintro ⟨σ', hAgree, _, hSat⟩
      have hEqual : σ' = σ := funext fun x => hAgree x List.not_mem_nil
      subst σ'
      exact hSat
  | cons x xs ih =>
    change (RawFormula.exists x (existsMany xs φ)).Sat Q I σ ↔ _
    rw [sat_exists]
    constructor
    · rintro ⟨d, hd, hSat⟩
      obtain ⟨σ', hAgree, hRange, hBody⟩ := (ih _).mp hSat
      obtain ⟨hAgree', hRange'⟩ :=
        (assignment_block_cons Q x xs σ σ').mpr
          ⟨d, hd, hAgree, hRange⟩
      exact ⟨σ', hAgree', hRange', hBody⟩
    · rintro ⟨σ', hAgree, hRange, hBody⟩
      obtain ⟨d, hd, hAgree', hRange'⟩ :=
        (assignment_block_cons Q x xs σ σ').mp ⟨hAgree, hRange⟩
      exact ⟨d, hd, (ih _).mpr ⟨σ', hAgree', hRange', hBody⟩⟩

/--
Universal blocks test all assignments varying their names
within `Q` and preserving all other values.
-/
public theorem sat_forallMany (xs : List (SortedVar ι))
    (φ : RawFormula Rel α ι δ) (Q : (s : ι) → Set (δ s))
    (I : Instance Γ δ) (σ : Assignment δ) :
    (forallMany xs φ).Sat Q I σ ↔
      ∀ σ' : Assignment δ,
        (∀ x, x ∉ xs → σ' x = σ x) →
        (∀ x ∈ xs, σ' x ∈ Q x.sort) → φ.Sat Q I σ' := by
  induction xs generalizing σ with
  | nil =>
    constructor
    · intro hSat σ' hAgree _
      have hEqual : σ' = σ := funext fun x => hAgree x List.not_mem_nil
      subst σ'
      exact hSat
    · intro hSat
      exact hSat σ (fun _ _ => rfl)
        (fun _ h => False.elim (List.not_mem_nil h))
  | cons x xs ih =>
    change (RawFormula.forall x (forallMany xs φ)).Sat Q I σ ↔ _
    rw [sat_forall]
    constructor
    · intro hSat σ' hAgree hRange
      obtain ⟨d, hd, hAgree', hRange'⟩ :=
        (assignment_block_cons Q x xs σ σ').mp ⟨hAgree, hRange⟩
      exact (ih _).mp (hSat d hd) σ' hAgree' hRange'
    · intro hSat d hd
      apply (ih _).mpr
      intro σ' hAgree hRange
      obtain ⟨hAgree', hRange'⟩ :=
        (assignment_block_cons Q x xs σ σ').mpr
          ⟨d, hd, hAgree, hRange⟩
      exact hSat σ' hAgree' hRange'

end RelCalc.RawFormula
