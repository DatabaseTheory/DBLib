/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.ShannonInequality
import DBLib.Polymatroid.Farkas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Shannon-flow inequalities on a finite ground set `V`. They are
the Shannon inequalities of the form
`∑ B, lam B * h(B) ≤ ∑ X, ∑ Y, w X Y * h(Y | X)`
with nonnegative weights `lam` and `w`, where the weights `lam`
add up to one. A collection of targets `B` or of conditional
terms `(X, Y)` is described by giving weight zero to everything
outside it.

Such an inequality is recognized by balancing flows on the
subsets of `V`. The conditional terms and the monotonicity and
submodularity inequalities move weight between sets. The
inequality holds for all polymatroids exactly when some choice
of nonnegative monotonicity weights `μ` and submodularity
weights `σ` delivers `lam Z` to every nonempty set `Z`.

Key declarations:

* `Polymatroid.IsShannonFlowInequality`
* `Polymatroid.isShannonFlowInequality_iff_isShannonInequality`
* `Polymatroid.ShannonFlow.excess`
* `Polymatroid.ShannonFlow.excess_eq_iff`
* `Polymatroid.isShannonFlowInequality_iff_excess_eq`
* `Polymatroid.isShannonFlowInequality_iff_exists_identity`
* `Polymatroid.isShannonFlowInequality_iff_le_excess`
* `Polymatroid.isShannonFlowInequality_single_iff_le_excess`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V] [Fintype V]

------------------------------------------------------------
-- Shannon-Flow Inequalities
------------------------------------------------------------

/--
The weights `lam` on targets and `w` on conditional terms are
nonnegative, `lam` has 1-norm one, and every polymatroid `h`
satisfies
`∑ B, lam B * h(B) ≤ ∑ X, ∑ Y, w X Y * h(Y | X)`.
-/
public structure IsShannonFlowInequality (lam : Finset V → ℝ)
    (w : Finset V → Finset V → ℝ) : Prop where
  /-- Target weights are nonnegative. -/
  target_nonneg : ∀ B, 0 ≤ lam B
  /-- Target weights add up to one. Being nonnegative, they have 1-norm one. -/
  target_sum : ∑ B, lam B = 1
  /-- Weights of conditional terms are nonnegative. -/
  cond_nonneg : ∀ X Y, 0 ≤ w X Y
  /-- The inequality holds for every polymatroid. -/
  le : ∀ h : Polymatroid V, ∑ B, lam B * h B ≤ ∑ X, ∑ Y, w X Y * h.cond Y X

------------------------------------------------------------
-- Excess
------------------------------------------------------------

/--
The excess of the set `Z`: the weight that it receives minus
the weight that it gives away.

* A term `h(Y | X)` with weight `w X Y` moves weight from `X`
  to `X ∪ Y`.
* A monotonicity inequality `h(X ∪ Y) ≥ h(X)` with weight
  `μ X Y` moves weight from `X ∪ Y` to `X`.
* A submodularity inequality with weight `σ X Y` moves weight
  from `X` and `Y` to `X ∪ Y` and `X ∩ Y`.
-/
@[expose] public def ShannonFlow.excess (w μ σ : Finset V → Finset V → ℝ) (Z : Finset V) : ℝ :=
  (∑ X, ∑ Y with X ∪ Y = Z, w X Y) - ∑ Y, w Z Y
  - (∑ X, ∑ Y with X ∪ Y = Z, μ X Y) + ∑ Y, μ Z Y
  + (∑ X, ∑ Y with X ∪ Y = Z, σ X Y) + (∑ X, ∑ Y with X ∩ Y = Z, σ X Y)
  - ∑ Y, σ Z Y - ∑ X, σ X Z

open ShannonFlow

/- Group the pairs `(X, Y)` by the set `f X Y`. -/
private theorem sum_fiber_mul (f : Finset V → Finset V → Finset V)
    (c : Finset V → Finset V → ℝ) (g : Finset V → ℝ) :
    ∑ Z, (∑ X, ∑ Y with f X Y = Z, c X Y) * g Z = ∑ X, ∑ Y, c X Y * g (f X Y) := by
  simp only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

/--
Pairing the excess with a set function `g` gives the weighted
conditional terms minus the weighted monotonicity and
submodularity terms. This holds for every `g`.
-/
public theorem ShannonFlow.sum_excess_mul (w μ σ : Finset V → Finset V → ℝ)
    (g : Finset V → ℝ) :
    ∑ Z, excess w μ σ Z * g Z =
      ∑ X, ∑ Y, w X Y * (g (X ∪ Y) - g X) -
      ∑ X, ∑ Y, μ X Y * (g (X ∪ Y) - g X) -
      ∑ X, ∑ Y, σ X Y * (g X + g Y - g (X ∪ Y) - g (X ∩ Y)) := by
  have hσ : ∑ Z, (∑ X, σ X Z) * g Z = ∑ X, ∑ Y, σ X Y * g Y := by
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  simp only [excess, add_mul, sub_mul, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sum_fiber_mul, hσ]
  simp only [Finset.sum_mul]
  linarith

/--
The excesses of all sets add up to zero, since weight is only
moved. A positive excess at a target therefore forces a negative
one elsewhere, which is why the balance conditions leave out the
empty set.
-/
public theorem ShannonFlow.sum_excess (w μ σ : Finset V → Finset V → ℝ) :
    ∑ Z, excess w μ σ Z = 0 := by
  have h := sum_excess_mul w μ σ fun _ => 1
  simp only [mul_one, sub_self, add_sub_cancel_right, mul_zero, Finset.sum_const_zero] at h
  exact h

/-- Scaling all weights by `c` scales the excess by `c`. -/
public theorem ShannonFlow.excess_mul (c : ℝ) (w μ σ : Finset V → Finset V → ℝ)
    (Z : Finset V) :
    excess (fun X Y => c * w X Y) (fun X Y => c * μ X Y) (fun X Y => c * σ X Y) Z =
      c * excess w μ σ Z := by
  simp only [excess, ← Finset.mul_sum]
  ring

/- The terms of a Shannon-flow inequality collected by set. -/
private theorem sum_coeff_mul (lam : Finset V → ℝ) (w : Finset V → Finset V → ℝ)
    (g : Finset V → ℝ) :
    ∑ Z, (excess w 0 0 Z - lam Z) * g Z =
      ∑ X, ∑ Y, w X Y * (g (X ∪ Y) - g X) - ∑ Z, lam Z * g Z := by
  simp only [sub_mul, Finset.sum_sub_distrib, sum_excess_mul, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, sub_zero]

/--
A Shannon-flow inequality is a Shannon inequality with
nonnegative weights whose target weights add up to one. The
coefficient of `h(Z)` is the excess from the conditional terms
alone, minus `lam Z`.
-/
public theorem isShannonFlowInequality_iff_isShannonInequality {lam : Finset V → ℝ}
    {w : Finset V → Finset V → ℝ} :
    IsShannonFlowInequality lam w ↔
      (∀ B, 0 ≤ lam B) ∧ ∑ B, lam B = 1 ∧ (∀ X Y, 0 ≤ w X Y) ∧
      IsShannonInequality (fun Z => excess w 0 0 Z - lam Z) := by
  constructor
  · rintro ⟨hlam, hsum, hw, hle⟩
    refine ⟨hlam, hsum, hw, fun h => ?_⟩
    rw [sum_coeff_mul]
    exact sub_nonneg.mpr (hle h)
  · rintro ⟨hlam, hsum, hw, ha⟩
    refine ⟨hlam, hsum, hw, fun h => ?_⟩
    have := ha h
    rw [sum_coeff_mul] at this
    exact sub_nonneg.mp this

------------------------------------------------------------
-- Flow Balance
------------------------------------------------------------

/--
The flow balance equations say that the target terms equal the
conditional terms minus the monotonicity and submodularity
terms, as an identity between set functions `g` with `g ∅ = 0`.
-/
public theorem ShannonFlow.excess_eq_iff {lam : Finset V → ℝ} {w μ σ : Finset V → Finset V → ℝ} :
    (∀ Z, Z ≠ ∅ → excess w μ σ Z = lam Z) ↔ ∀ g : Finset V → ℝ, g ∅ = 0 →
      ∑ Z, lam Z * g Z =
        ∑ X, ∑ Y, w X Y * (g (X ∪ Y) - g X) -
        ∑ X, ∑ Y, μ X Y * (g (X ∪ Y) - g X) -
        ∑ X, ∑ Y, σ X Y * (g X + g Y - g (X ∪ Y) - g (X ∩ Y)) := by
  constructor
  · intro hbal g hg
    rw [← sum_excess_mul]
    refine Finset.sum_congr rfl fun Z _ => ?_
    by_cases hZ : Z = ∅
    · rw [hZ, hg, mul_zero, mul_zero]
    · rw [hbal Z hZ]
  · intro hid Z hZ
    -- The function that is one at `Z` and zero elsewhere picks out the equation at `Z`.
    have h := hid (Pi.single Z 1) (Pi.single_eq_of_ne hZ.symm 1)
    rw [← sum_excess_mul] at h
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h
    exact h.symm

/--
Enough excess at every nonempty set proves the inequality. The
weights `lam` and `w` are arbitrary here.
-/
public theorem ShannonFlow.sum_le_of_le_excess {lam : Finset V → ℝ}
    {w μ σ : Finset V → Finset V → ℝ}
    (hμ : ∀ X Y, 0 ≤ μ X Y) (hσ : ∀ X Y, 0 ≤ σ X Y)
    (hbal : ∀ Z, Z ≠ ∅ → lam Z ≤ excess w μ σ Z) (h : Polymatroid V) :
    ∑ B, lam B * h B ≤ ∑ X, ∑ Y, w X Y * h.cond Y X := by
  have h₁ : ∑ B, lam B * h B ≤ ∑ B, excess w μ σ B * h B := by
    refine Finset.sum_le_sum fun B _ => ?_
    by_cases hB : B = ∅
    · rw [hB, h.map_empty, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hbal B hB) (h.nonneg B)
  have h₂ : 0 ≤ ∑ X, ∑ Y, μ X Y * (h (X ∪ Y) - h X) :=
    Finset.sum_nonneg fun X _ => Finset.sum_nonneg fun Y _ =>
      mul_nonneg (hμ X Y) (h.cond_nonneg Y X)
  have h₃ : 0 ≤ ∑ X, ∑ Y, σ X Y * (h X + h Y - h (X ∪ Y) - h (X ∩ Y)) :=
    Finset.sum_nonneg fun X _ => Finset.sum_nonneg fun Y _ =>
      mul_nonneg (hσ X Y) (by linarith [h.submodular X Y])
  rw [sum_excess_mul] at h₁
  unfold Polymatroid.cond
  linarith

/- The weights given by Farkas' lemma balance the flow. -/
private theorem exists_excess_eq {lam : Finset V → ℝ} {w : Finset V → Finset V → ℝ}
    (hSF : IsShannonFlowInequality lam w) :
    ∃ μ σ : Finset V → Finset V → ℝ, (∀ X Y, 0 ≤ μ X Y) ∧ (∀ X Y, 0 ≤ σ X Y) ∧
      ∀ Z, Z ≠ ∅ → excess w μ σ Z = lam Z := by
  obtain ⟨μ, σ, hμ, hσ, hid⟩ := isShannonInequality_iff_exists_witness.mp
    (isShannonFlowInequality_iff_isShannonInequality.mp hSF).2.2.2
  refine ⟨μ, σ, hμ, hσ, excess_eq_iff.mpr fun g hg => ?_⟩
  have h := hid g
  simp only [hg, sub_zero] at h
  rw [sum_coeff_mul] at h
  linarith

/--
Flow balance equations. Nonnegative weights `lam` and `w`, with
`lam` adding up to one, give a Shannon-flow inequality exactly
when there are nonnegative weights `μ` and `σ` for which the
excess of every nonempty set `Z` equals `lam Z`. The pair
`(μ, σ)` is a witness.
-/
public theorem isShannonFlowInequality_iff_excess_eq {lam : Finset V → ℝ}
    {w : Finset V → Finset V → ℝ} (hlam : ∀ B, 0 ≤ lam B) (hsum : ∑ B, lam B = 1)
    (hw : ∀ X Y, 0 ≤ w X Y) :
    IsShannonFlowInequality lam w ↔
      ∃ μ σ : Finset V → Finset V → ℝ, (∀ X Y, 0 ≤ μ X Y) ∧ (∀ X Y, 0 ≤ σ X Y) ∧
        ∀ Z, Z ≠ ∅ → excess w μ σ Z = lam Z := by
  refine ⟨exists_excess_eq, ?_⟩
  rintro ⟨μ, σ, hμ, hσ, hbal⟩
  exact ⟨hlam, hsum, hw, sum_le_of_le_excess hμ hσ fun Z hZ => (hbal Z hZ).ge⟩

/--
The identity form. Weights `lam` and `w`, with `lam` adding up to
one, give a Shannon-flow inequality exactly when there are
nonnegative weights `μ` and `σ` for which the target terms equal
the conditional terms minus the monotonicity and submodularity
terms. This is an identity between all set functions `g` with
`g ∅ = 0`, not only polymatroids.
-/
public theorem isShannonFlowInequality_iff_exists_identity {lam : Finset V → ℝ}
    {w : Finset V → Finset V → ℝ} (hlam : ∀ B, 0 ≤ lam B) (hsum : ∑ B, lam B = 1)
    (hw : ∀ X Y, 0 ≤ w X Y) :
    IsShannonFlowInequality lam w ↔
      ∃ μ σ : Finset V → Finset V → ℝ, (∀ X Y, 0 ≤ μ X Y) ∧ (∀ X Y, 0 ≤ σ X Y) ∧
        ∀ g : Finset V → ℝ, g ∅ = 0 →
          ∑ Z, lam Z * g Z =
            ∑ X, ∑ Y, w X Y * (g (X ∪ Y) - g X) -
            ∑ X, ∑ Y, μ X Y * (g (X ∪ Y) - g X) -
            ∑ X, ∑ Y, σ X Y * (g X + g Y - g (X ∪ Y) - g (X ∩ Y)) := by
  simp only [isShannonFlowInequality_iff_excess_eq hlam hsum hw, excess_eq_iff]

/--
The flow balance condition with inequalities: it is enough that
every nonempty set `Z` receives at least `lam Z`. Extra weight
can be discarded by monotonicity.
-/
public theorem isShannonFlowInequality_iff_le_excess {lam : Finset V → ℝ}
    {w : Finset V → Finset V → ℝ} (hlam : ∀ B, 0 ≤ lam B) (hsum : ∑ B, lam B = 1)
    (hw : ∀ X Y, 0 ≤ w X Y) :
    IsShannonFlowInequality lam w ↔
      ∃ μ σ : Finset V → Finset V → ℝ, (∀ X Y, 0 ≤ μ X Y) ∧ (∀ X Y, 0 ≤ σ X Y) ∧
        ∀ Z, Z ≠ ∅ → lam Z ≤ excess w μ σ Z := by
  constructor
  · intro hSF
    obtain ⟨μ, σ, hμ, hσ, hbal⟩ := exists_excess_eq hSF
    exact ⟨μ, σ, hμ, hσ, fun Z hZ => (hbal Z hZ).ge⟩
  · rintro ⟨μ, σ, hμ, hσ, hbal⟩
    exact ⟨hlam, hsum, hw, sum_le_of_le_excess hμ hσ hbal⟩

/--
The flow balance condition for a single nonempty target `B`,
such as the whole ground set. The inequality
`h(B) ≤ ∑ X, ∑ Y, w X Y * h(Y | X)` holds for every polymatroid
exactly when some `μ` and `σ` give `B` an excess of at least one
and every other nonempty set a nonnegative excess.
-/
public theorem isShannonFlowInequality_single_iff_le_excess {B : Finset V} (hB : B ≠ ∅)
    {w : Finset V → Finset V → ℝ} (hw : ∀ X Y, 0 ≤ w X Y) :
    IsShannonFlowInequality (Pi.single B 1) w ↔
      ∃ μ σ : Finset V → Finset V → ℝ, (∀ X Y, 0 ≤ μ X Y) ∧ (∀ X Y, 0 ≤ σ X Y) ∧
        (∀ Z, Z ≠ ∅ → Z ≠ B → 0 ≤ excess w μ σ Z) ∧ 1 ≤ excess w μ σ B := by
  have hlam : ∀ Z, 0 ≤ (Pi.single B 1 : Finset V → ℝ) Z := fun Z => by
    rw [Pi.single_apply]
    split_ifs <;> first | exact zero_le_one | exact le_rfl
  have hsum : ∑ Z, (Pi.single B 1 : Finset V → ℝ) Z = 1 := by
    simp only [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [isShannonFlowInequality_iff_le_excess hlam hsum hw]
  constructor
  · rintro ⟨μ, σ, hμ, hσ, hbal⟩
    refine ⟨μ, σ, hμ, hσ, fun Z hZ hZB => ?_, ?_⟩
    · exact (hlam Z).trans (hbal Z hZ)
    · have h := hbal B hB
      rwa [Pi.single_eq_same] at h
  · rintro ⟨μ, σ, hμ, hσ, hOther, hTarget⟩
    refine ⟨μ, σ, hμ, hσ, fun Z hZ => ?_⟩
    by_cases hZB : Z = B
    · rw [hZB, Pi.single_eq_same]
      exact hTarget
    · rw [Pi.single_eq_of_ne hZB]
      exact hOther Z hZ hZB

end Polymatroid
