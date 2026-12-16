/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
A degree constraint `(X, Y, N)` says that each value of `X`
occurs with at most `N` values of `Y`. Cardinality bounds
and functional dependencies are special cases.

This file gives the constraint as syntax over a ground type
and says when a polymatroid satisfies it. Satisfaction by a
relation is defined in `DBLib.QueryOptimization.CardinalityEstimation.RelationDegree`.

Key declarations:

* `DegreeConstraint`
* `Polymatroid.Satisfies`
-/

------------------------------------------------------------
-- Degree Constraints
------------------------------------------------------------

/--
At most `bound` values of `target` for each value of
`given`. The two sets may overlap.
-/
public structure DegreeConstraint (V : Type*) where
  /-- The conditioning set `X`. -/
  given : Finset V
  /-- The set `Y` whose values are counted. -/
  target : Finset V
  /-- The maximum number `N` of values. -/
  bound : ℕ

namespace DegreeConstraint

variable {V : Type*}

/-- At most `N` values of `Y` in total. -/
@[expose] public def cardinality (Y : Finset V) (N : ℕ) : DegreeConstraint V :=
  ⟨∅, Y, N⟩

/-- The functional dependency `X → Y`. -/
@[expose] public def functional (X Y : Finset V) : DegreeConstraint V :=
  ⟨X, Y, 1⟩

end DegreeConstraint

------------------------------------------------------------
-- Satisfaction by Polymatroids
------------------------------------------------------------

namespace Polymatroid

variable {V : Type*} [DecidableEq V]

/--
A polymatroid satisfies `(X, Y, N)` when
`h(Y | X) ≤ log N`, using the natural logarithm.
-/
@[expose] public def Satisfies (h : Polymatroid V) (c : DegreeConstraint V) : Prop :=
  h.cond c.target c.given ≤ Real.log c.bound

/-- A cardinality constraint bounds an unconditional value. -/
public theorem satisfies_cardinality_iff (h : Polymatroid V) (Y : Finset V) (N : ℕ) :
    h.Satisfies (.cardinality Y N) ↔ h Y ≤ Real.log N := by
  change h.cond Y ∅ ≤ Real.log N ↔ _
  rw [h.cond_empty]

/-- A functional dependency adds no value to its left side. -/
public theorem satisfies_functional_iff (h : Polymatroid V) (X Y : Finset V) :
    h.Satisfies (.functional X Y) ↔ h (X ∪ Y) = h X := by
  change h (X ∪ Y) - h X ≤ Real.log ((1 : ℕ) : ℝ) ↔ _
  rw [Nat.cast_one, Real.log_one, sub_nonpos]
  exact ⟨fun hLe => hLe.antisymm (h.mono Finset.subset_union_left), fun hEq => hEq.le⟩

/-- The zero polymatroid satisfies every constraint. -/
public theorem zero_satisfies (c : DegreeConstraint V) :
    (0 : Polymatroid V).Satisfies c := by
  change (0 : ℝ) - 0 ≤ _
  rw [sub_zero]
  exact Real.log_natCast_nonneg c.bound

end Polymatroid
