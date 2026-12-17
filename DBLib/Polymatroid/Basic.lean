/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
A polymatroid is a set function that vanishes on the empty
set, is monotone, and is submodular. The theory here does
not mention databases.

Conditional terms `h(Y | X) = h(X ∪ Y) - h(X)` are defined
for any finite sets `X` and `Y`, which may overlap. They satisfy
the chain rule and do not increase when `X` grows. These laws
are the steps of Shannon-flow proof sequences. Conditioning every
term on the same set `T` gives a polymatroid again, the
contraction by `T`.

A conic combination is a linear combination with nonnegative
coefficients. Polymatroids are closed under finite ones.

The ground type `V` may be infinite, since a polymatroid is
only evaluated on finite sets.

Key declarations:

* `Polymatroid`
* `Polymatroid.cond`
* `Polymatroid.contract`
* `Polymatroid.conic`
-/

------------------------------------------------------------
-- Polymatroids
------------------------------------------------------------

/-- A monotone submodular set function with `h ∅ = 0`. -/
public structure Polymatroid (V : Type*) [DecidableEq V] where
  /-- The value of the polymatroid on a finite set. -/
  toFun : Finset V → ℝ
  /-- The empty set has value zero. -/
  map_empty : toFun ∅ = 0
  /-- Larger sets have larger values. -/
  mono : ∀ ⦃X Y : Finset V⦄, X ⊆ Y → toFun X ≤ toFun Y
  /-- Union and intersection together have no larger value. -/
  submodular : ∀ X Y : Finset V,
    toFun (X ∪ Y) + toFun (X ∩ Y) ≤ toFun X + toFun Y

namespace Polymatroid

variable {V : Type*} [DecidableEq V]

/--
Write `h X` for the value of a polymatroid `h` at a finite set `X`.
Here `coe` is short for "coercion", since `h` is treated as a
function.
-/
public instance : CoeFun (Polymatroid V) (fun _ => Finset V → ℝ) where
  coe := toFun

/-- Polymatroids with equal values are equal. -/
@[ext] public theorem ext {h k : Polymatroid V} (hEq : ∀ X, h X = k X) : h = k := by
  cases h
  cases k
  congr 1
  exact funext hEq

variable (h : Polymatroid V)

/-- Every value is nonnegative. -/
public theorem nonneg (X : Finset V) : 0 ≤ h X :=
  h.map_empty.symm.le.trans (h.mono (Finset.empty_subset X))

/-- A polymatroid is subadditive. -/
public theorem subadditive (X Y : Finset V) : h (X ∪ Y) ≤ h X + h Y := by
  linarith [h.submodular X Y, h.nonneg (X ∩ Y)]

/-- The polymatroid that is zero on every set. -/
public instance : Zero (Polymatroid V) where
  zero :=
    { toFun := fun _ => 0
      map_empty := rfl
      mono := fun _ _ _ => le_rfl
      submodular := fun _ _ => le_rfl }

/-- The zero polymatroid has value zero everywhere. -/
public theorem zero_apply (X : Finset V) : (0 : Polymatroid V) X = 0 := rfl

end Polymatroid

------------------------------------------------------------
-- Conditional Values
------------------------------------------------------------

namespace Polymatroid

variable {V : Type*} [DecidableEq V] (h : Polymatroid V)

/-- The conditional value `h(Y | X) = h(X ∪ Y) - h(X)`. -/
@[expose] public def cond (Y X : Finset V) : ℝ := h (X ∪ Y) - h X

/-- Conditioning on the empty set: `h(Y | ∅) = h(Y)`. -/
public theorem cond_empty (Y : Finset V) : h.cond Y ∅ = h Y := by
  rw [cond, Finset.empty_union, h.map_empty, sub_zero]

/-- Conditional values are nonnegative: `h(Y | X) ≥ 0`. -/
public theorem cond_nonneg (Y X : Finset V) : 0 ≤ h.cond Y X :=
  sub_nonneg.mpr (h.mono Finset.subset_union_left)

/-- The chain rule: `h(X) + h(Y | X) = h(X ∪ Y)`. -/
public theorem composition (X Y : Finset V) : h X + h.cond Y X = h (X ∪ Y) :=
  add_sub_cancel (h X) (h (X ∪ Y))

/--
Conditioning on more leads to a smaller value:
`h(Y | Z) ≤ h(Y | X)` when `X ⊆ Z`.
-/
public theorem cond_anti_mono (Y : Finset V) {X Z : Finset V} (hXZ : X ⊆ Z) :
    h.cond Y Z ≤ h.cond Y X := by
  have hSub := h.submodular Z (X ∪ Y)
  have hUnion : Z ∪ (X ∪ Y) = Z ∪ Y := by
    rw [← Finset.union_assoc, Finset.union_eq_left.mpr hXZ]
  have hInter : h X ≤ h (Z ∩ (X ∪ Y)) :=
    h.mono (Finset.subset_inter hXZ Finset.subset_union_left)
  rw [hUnion] at hSub
  unfold cond
  linarith

/-- Conditioning cannot increase a value: `h(Y | X) ≤ h(Y)`. -/
public theorem cond_le (Y X : Finset V) : h.cond Y X ≤ h Y :=
  (h.cond_anti_mono Y (Finset.empty_subset X)).trans_eq (h.cond_empty Y)

/-- The contraction of `h` by `T`: the polymatroid with the value `h(Z | T)` at `Z`. -/
@[expose] public def contract (T : Finset V) : Polymatroid V where
  toFun Z := h.cond Z T
  map_empty := by rw [cond, Finset.union_empty, sub_self]
  mono _ _ hXY := sub_le_sub_right (h.mono (Finset.union_subset_union_right hXY)) _
  submodular X Y := by
    have h' := h.submodular (T ∪ X) (T ∪ Y)
    rw [← Finset.union_union_distrib_left, ← Finset.union_inter_distrib_left] at h'
    unfold cond
    linarith

/-- Conditional values of the contraction: the value of `h(Y | X)` becomes `h(Y | T ∪ X)`. -/
public theorem contract_cond (T X Y : Finset V) :
    (h.contract T).cond Y X = h.cond Y (T ∪ X) := by
  change (h (T ∪ (X ∪ Y)) - h T) - (h (T ∪ X) - h T) = h (T ∪ X ∪ Y) - h (T ∪ X)
  rw [← Finset.union_assoc, sub_sub_sub_cancel_right]

end Polymatroid

------------------------------------------------------------
-- Conic Combinations
------------------------------------------------------------

namespace Polymatroid

variable {V ι : Type*} [DecidableEq V]

/--
A conic combination `∑ i ∈ s, c i * p i` of polymatroids, with
nonnegative coefficients `c i`, is a polymatroid.
-/
@[expose] public def conic (s : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (p : ι → Polymatroid V) : Polymatroid V where
  toFun X := ∑ i ∈ s, c i * p i X
  map_empty := Finset.sum_eq_zero fun i _ => by rw [(p i).map_empty, mul_zero]
  mono _ _ hXY := Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left ((p i).mono hXY) (hc i hi)
  submodular X Y := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((p i).submodular X Y) (hc i hi)

/-- The value of a conic combination. -/
public theorem conic_apply (s : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (p : ι → Polymatroid V) (X : Finset V) :
    conic s c hc p X = ∑ i ∈ s, c i * p i X := by rfl

end Polymatroid
