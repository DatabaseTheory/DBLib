/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
Shannon inequalities on a finite ground set `V`. A vector `a`
with one coefficient for each subset of `V` stands for the
linear inequality `∑ X, a X * h X ≥ 0`. It is a Shannon
inequality when every polymatroid `h` satisfies it.

Monotonicity and submodularity are the basic Shannon
inequalities. Their conic combinations are Shannon
inequalities too.

Key declarations:

* `Polymatroid.IsShannonInequality`
* `Polymatroid.isShannonInequality_mono`
* `Polymatroid.isShannonInequality_submodular`
* `Polymatroid.IsShannonInequality.conic`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V] [Fintype V]

/--
The coefficients `a` give a Shannon inequality when
`∑ X, a X * h X ≥ 0` for every polymatroid `h`.
-/
@[expose] public def IsShannonInequality (a : Finset V → ℝ) : Prop :=
  ∀ h : Polymatroid V, 0 ≤ ∑ X, a X * h X

/- The vector with a single coefficient one picks out one value. -/
private theorem sum_single_mul (h : Polymatroid V) (Y : Finset V) :
    ∑ X, (Pi.single Y 1 : Finset V → ℝ) X * h X = h Y := by
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- Monotonicity: `h(Y) - h(X) ≥ 0` when `X ⊆ Y`. -/
public theorem isShannonInequality_mono {X Y : Finset V} (hXY : X ⊆ Y) :
    IsShannonInequality (Pi.single Y 1 - Pi.single X 1) := by
  intro h
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sum_single_mul]
  exact sub_nonneg.mpr (h.mono hXY)

/-- Submodularity: `h(X) + h(Y) - h(X ∪ Y) - h(X ∩ Y) ≥ 0`. -/
public theorem isShannonInequality_submodular (X Y : Finset V) :
    IsShannonInequality
      (Pi.single X 1 + Pi.single Y 1 - Pi.single (X ∪ Y) 1 - Pi.single (X ∩ Y) 1) := by
  intro h
  simp only [Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sum_single_mul]
  linarith [h.submodular X Y]

/-- A conic combination of Shannon inequalities is a Shannon inequality. -/
public theorem IsShannonInequality.conic {ι : Type*} {s : Finset ι} {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) {a : ι → Finset V → ℝ} (ha : ∀ i ∈ s, IsShannonInequality (a i)) :
    IsShannonInequality (fun X => ∑ i ∈ s, c i * a i X) := by
  intro h
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun i hi => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_nonneg (hc i hi) (ha i hi h)

end Polymatroid
