/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Theory.Core.Variables

/-!
An assignment gives each sorted variable a value of its
interpreted sort. Updates replace one variable's value
and leave every other variable unchanged.

Key declarations:

* `Assignment`
-/

noncomputable section

------------------------------------------------------------
-- Assignments
------------------------------------------------------------

/-- A value of the correct sort for every variable. -/
public abbrev Assignment {ι : Type} (δ : ι → Type) : Type :=
  (x : SortedVar ι) → δ x.sort

namespace Assignment

variable {ι : Type} [Sorts ι] {δ : ι → Type}

/-- Replace the value of one sorted variable. -/
public def update (σ : Assignment δ) (x : SortedVar ι)
    (d : δ x.sort) : Assignment δ :=
  Function.update σ x d

/-- An updated variable has the replacement value. -/
public theorem update_same (σ : Assignment δ)
    (x : SortedVar ι) (d : δ x.sort) :
    σ.update x d x = d := by
  unfold update
  exact Function.update_self x d σ

/-- Other sorted variables retain their values. -/
public theorem update_ne (σ : Assignment δ)
    {x y : SortedVar ι} (d : δ x.sort) (h : y ≠ x) :
    σ.update x d y = σ y := by
  unfold update
  exact Function.update_of_ne h d σ

/-- Replacing a value by itself changes nothing. -/
public theorem update_self (σ : Assignment δ)
    (x : SortedVar ι) : σ.update x (σ x) = σ := by
  funext y
  by_cases h : y = x
  · subst y
    exact update_same σ x (σ x)
  · exact update_ne σ (σ x) h

/-- A second replacement of the same variable wins. -/
public theorem update_update (σ : Assignment δ)
    (x : SortedVar ι) (d e : δ x.sort) :
    (σ.update x d).update x e = σ.update x e := by
  funext y
  by_cases h : y = x
  · subst y
    rw [update_same, update_same]
  · rw [update_ne _ _ h, update_ne _ _ h, update_ne _ _ h]

/-- Replacements of distinct sorted variables commute. -/
public theorem update_comm (σ : Assignment δ)
    {x y : SortedVar ι} (d : δ x.sort) (e : δ y.sort)
    (h : x ≠ y) :
    (σ.update x d).update y e = (σ.update y e).update x d := by
  funext z
  by_cases hx : z = x
  · subst z
    rw [update_ne _ _ h, update_same, update_same]
  · by_cases hy : z = y
    · subst z
      rw [update_same, update_ne _ _ hx, update_same]
    · rw [update_ne _ _ hy, update_ne _ _ hx,
        update_ne _ _ hx, update_ne _ _ hy]

/-- Updating an omitted variable restores its guard. -/
public theorem range_update_of_erase
    (Q : (s : ι) → Set (δ s)) (ys : Finset (SortedVar ι))
    (x : SortedVar ι) (σ : Assignment δ) (d : δ x.sort)
    (hRange : ∀ y ∈ ys.erase x, σ y ∈ Q y.sort) (hd : d ∈ Q x.sort) :
    ∀ y ∈ ys, σ.update x d y ∈ Q y.sort := by
  intro y hy
  by_cases hxy : y = x
  · subst y
    rw [Assignment.update_same]
    exact hd
  · rw [Assignment.update_ne σ d hxy]
    exact hRange y (Finset.mem_erase.mpr ⟨hxy, hy⟩)

end Assignment
