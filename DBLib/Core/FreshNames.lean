/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Mathlib.Data.Finset.Insert

/-!
Allocate fresh names for a finite list of source identities.
Allocation avoids an initial finite set and is injective
on the listed identities. Unlisted identities share the
fallback, so global injectivity is not claimed.

Key declarations:

* `FreshNames.assign`
* `FreshNames.assign_not_mem`
* `FreshNames.assign_injective`
-/

namespace FreshNames

variable {κ α : Type*} [DecidableEq κ] [DecidableEq α]

/--
Allocate one name to each listed source identity.
Unlisted identities deterministically use the fallback.
-/
@[expose] public def assign (fresh : Finset α → α) :
    Finset α → List κ → κ → α
  | _, [], _ => fresh ∅
  | A, x :: xs, y =>
    if y = x then fresh A
    else assign fresh (insert (fresh A) A) xs y

/- Every allocated name avoids the initial exclusions. -/
private theorem allocation_not_mem
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (xs : List κ) (A : Finset α)
    {x : κ} (hx : x ∈ xs) :
    assign fresh A xs x ∉ A := by
  induction xs generalizing A with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hxy : x = y
    · subst x
      simpa only [assign, ite_true] using hFresh A
    · rw [assign, ite_eq_right hxy]
      exact fun ha => ih _ ((List.mem_cons.mp hx).resolve_left hxy)
        (Finset.mem_insert_of_mem ha)

/- Distinct listed identities receive distinct names. -/
private theorem allocation_injective
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (xs : List κ) (A : Finset α)
    {x y : κ} (hx : x ∈ xs) (hy : y ∈ xs)
    (hEqual : assign fresh A xs x =
      assign fresh A xs y) : x = y := by
  induction xs generalizing A with
  | nil => cases hx
  | cons z zs ih =>
    by_cases hxz : x = z
    · subst x
      by_cases hyz : y = z
      · exact hyz.symm
      · rw [assign, ite_eq_left rfl, assign, ite_eq_right hyz] at hEqual
        have hAvoid := allocation_not_mem fresh hFresh zs
          (insert (fresh A) A) ((List.mem_cons.mp hy).resolve_left hyz)
        exact False.elim (hAvoid (hEqual ▸ Finset.mem_insert_self _ _))
    · by_cases hyz : y = z
      · subst y
        rw [assign, ite_eq_right hxz, assign, ite_eq_left rfl] at hEqual
        have hAvoid := allocation_not_mem fresh hFresh zs
          (insert (fresh A) A) ((List.mem_cons.mp hx).resolve_left hxz)
        exact False.elim (hAvoid (hEqual.symm ▸ Finset.mem_insert_self _ _))
      · rw [assign, ite_eq_right hxz, assign, ite_eq_right hyz] at hEqual
        exact ih _ ((List.mem_cons.mp hx).resolve_left hxz)
          ((List.mem_cons.mp hy).resolve_left hyz) hEqual

/-- Allocated identities avoid every reserved name. -/
public theorem assign_not_mem
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List κ)
    {x : κ} (hx : x ∈ xs) :
    assign fresh A xs x ∉ A :=
  allocation_not_mem fresh hFresh xs A hx

/-- Distinct listed identities have distinct names. -/
public theorem assign_injective
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List κ)
    {x y : κ} (hx : x ∈ xs) (hy : y ∈ xs)
    (h : assign fresh A xs x = assign fresh A xs y) :
    x = y :=
  allocation_injective fresh hFresh xs A hx hy h

end FreshNames
