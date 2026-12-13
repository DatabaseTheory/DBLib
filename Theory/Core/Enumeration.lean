/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Mathlib.Data.Finset.Sort

/-!
Ordered finite-set enumeration for kernel execution.
Insertion sorting descends through the multiset quotient
because its result is invariant under permutations.
The supplied order determines the resulting list.
-/

namespace Enumeration

variable {α : Type*} [LinearOrder α]

/--
Insert at the first greater or equal list element.

API tags: `kernel-reducible`.
Requires reducing lists and the supplied comparison.
-/
@[expose] public def orderedInsert (a : α) : List α → List α
  | [] => [a]
  | b :: xs => if a ≤ b then a :: b :: xs
    else b :: orderedInsert a xs

/- The reference insertion matches the sorting library. -/
private theorem orderedInsert_eq (a : α) (xs : List α) :
    orderedInsert a xs = xs.orderedInsert (· ≤ ·) a := by
  induction xs with
  | nil => rw [orderedInsert, List.orderedInsert_nil]
  | cons b xs ih =>
    rw [orderedInsert, List.orderedInsert_cons, ih]

/- Folding reference insertion gives insertion sorting. -/
private theorem foldr_orderedInsert_eq (xs : List α) :
    xs.foldr orderedInsert [] = xs.insertionSort (· ≤ ·) := by
  induction xs with
  | nil => rw [List.foldr_nil, List.insertionSort_nil]
  | cons a xs ih =>
    rw [List.foldr_cons, List.insertionSort_cons, ih, orderedInsert_eq]

/--
Enumerate a finite set in increasing order.

API tags: `kernel-reducible`.
Requires reducing finite sets and supplied comparisons.
-/
@[expose] public def elements (A : Finset α) : List α :=
  Quot.liftOn A.val (fun xs => xs.foldr orderedInsert [])
    (fun xs ys h => by
      change xs.foldr orderedInsert [] = ys.foldr orderedInsert []
      rw [foldr_orderedInsert_eq, foldr_orderedInsert_eq]
      have hPerm := (List.perm_insertionSort (· ≤ ·) xs).trans
        (h.trans (List.perm_insertionSort (· ≤ ·) ys).symm)
      exact hPerm.eq_of_pairwise'
        (List.pairwise_insertionSort (· ≤ ·) xs)
        (List.pairwise_insertionSort (· ≤ ·) ys))

/- The enumeration agrees with mathematical sorting. -/
private theorem elements_eq_sort (A : Finset α) :
    elements A = A.sort := by
  rcases A with ⟨s, hs⟩
  induction s using Quot.inductionOn
  rename_i xs
  change xs.foldr orderedInsert [] = xs.mergeSort _
  rw [foldr_orderedInsert_eq, List.mergeSort_eq_insertionSort]

/-- Enumeration contains exactly the finite-set members. -/
public theorem mem_elements {A : Finset α} {a : α} :
    a ∈ elements A ↔ a ∈ A := by
  rw [elements_eq_sort]
  exact Finset.mem_sort _

/-- Finite-set enumeration introduces no duplicates. -/
public theorem elements_nodup (A : Finset α) :
    (elements A).Nodup := by
  rw [elements_eq_sort]
  exact Finset.sort_nodup _ _

/-- Forgetting enumeration order recovers the input set. -/
public theorem toFinset_elements (A : Finset α) :
    (elements A).toFinset = A := by
  apply Finset.ext
  intro a
  exact List.mem_toFinset.trans mem_elements

end Enumeration
