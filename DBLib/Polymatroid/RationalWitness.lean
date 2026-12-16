/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.ShannonFlow
import DBLib.Polymatroid.Farkas
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith

/-!
Rational witnesses. When the coefficients of a Shannon
inequality are rational, the monotonicity weights `μ` and the
submodularity weights `σ` of a witness can be chosen rational
too. Clearing denominators then turns a rational Shannon-flow
inequality into an integral one, which is where proof sequences
begin.

The proof applies Farkas' lemma over the rationals. A
rational-valued polymatroid is also a real one, so a Shannon
inequality holds for it.

Key declarations:

* `Polymatroid.isShannonInequality_iff_exists_rat_witness`
* `Polymatroid.isShannonFlowInequality_iff_exists_rat_excess_eq`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V] [Fintype V]

open ShannonFlow

/- Rational weights that balance the coefficient of each nonempty set. -/
private theorem exists_rat_excess_eq {a : Finset V → ℚ}
    (ha : IsShannonInequality fun X => (a X : ℝ)) :
    ∃ μ σ : Finset V → Finset V → ℚ, (∀ X Y, 0 ≤ μ X Y) ∧ (∀ X Y, 0 ≤ σ X Y) ∧
      ∀ Z, Z ≠ ∅ → excess 0 (fun X Y => (μ X Y : ℝ)) (fun X Y => (σ X Y : ℝ)) Z = -(a Z : ℝ) := by
  obtain ⟨μ, σ, hμ, hσ, hid⟩ := exists_witness (a := a) fun g hEmpty hMono hSub => by
    -- View the rational function `g` as a real polymatroid.
    have h := ha
      { toFun := fun X => (g X : ℝ)
        map_empty := by rw [hEmpty, Rat.cast_zero]
        mono := fun X Y hXY => Rat.cast_le.mpr (hMono X Y hXY)
        submodular := fun X Y => by exact_mod_cast hSub X Y }
    change 0 ≤ ∑ X, (a X : ℝ) * (g X : ℝ) at h
    exact_mod_cast h
  refine ⟨μ, σ, hμ, hσ, fun Z hZ => ?_⟩
  -- Compare the coefficients of `h(Z)` in the rational identity.
  have h₁ := hid (Pi.single Z 1)
  have h₂ := sum_excess_mul 0 (fun X Y => (μ X Y : ℝ)) (fun X Y => (σ X Y : ℝ))
    fun X => ((Pi.single Z 1 : Finset V → ℚ) X : ℝ)
  have h₃ : ∑ X, a X * ((Pi.single Z 1 : Finset V → ℚ) X - (Pi.single Z 1 : Finset V → ℚ) ∅) =
      a Z := by
    simp only [Pi.single_eq_of_ne hZ.symm, sub_zero, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h₄ : ∑ X, excess 0 (fun X Y => (μ X Y : ℝ)) (fun X Y => (σ X Y : ℝ)) X *
      ((Pi.single Z 1 : Finset V → ℚ) X : ℝ) =
      excess 0 (fun X Y => (μ X Y : ℝ)) (fun X Y => (σ X Y : ℝ)) Z := by
    simp only [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h₃] at h₁
  have h₅ := congrArg (Rat.cast : ℚ → ℝ) h₁
  push_cast at h₅
  rw [h₄] at h₂
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h₂
  linarith

/--
A Shannon inequality with rational coefficients has a witness
with rational weights. The identity holds for every real set
function `h`.
-/
public theorem isShannonInequality_iff_exists_rat_witness {a : Finset V → ℚ} :
    IsShannonInequality (fun X => (a X : ℝ)) ↔ ∃ μ σ : Finset V → Finset V → ℚ,
      (∀ X Y, 0 ≤ μ X Y) ∧ (∀ X Y, 0 ≤ σ X Y) ∧ ∀ h : Finset V → ℝ,
        ∑ X, (a X : ℝ) * (h X - h ∅) =
          ∑ X, ∑ Y, (μ X Y : ℝ) * (h (X ∪ Y) - h X) +
          ∑ X, ∑ Y, (σ X Y : ℝ) * (h X + h Y - h (X ∪ Y) - h (X ∩ Y)) := by
  constructor
  · intro ha
    obtain ⟨μ, σ, hμ, hσ, hbal⟩ := exists_rat_excess_eq ha
    refine ⟨μ, σ, hμ, hσ, fun h => ?_⟩
    have hid := (excess_eq_iff (lam := fun Z => -(a Z : ℝ))).mp hbal
      (fun X => h X - h ∅) (sub_self _)
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_mul, Finset.sum_neg_distrib,
      sub_sub_sub_cancel_right] at hid
    have hσ' : ∀ X Y, h X - h ∅ + (h Y - h ∅) - (h (X ∪ Y) - h ∅) - (h (X ∩ Y) - h ∅) =
        h X + h Y - h (X ∪ Y) - h (X ∩ Y) := fun X Y => by linarith
    simp only [hσ'] at hid
    linarith
  · rintro ⟨μ, σ, hμ, hσ, hid⟩
    exact isShannonInequality_iff_exists_witness.mpr
      ⟨fun X Y => μ X Y, fun X Y => σ X Y, fun X Y => Rat.cast_nonneg.mpr (hμ X Y),
        fun X Y => Rat.cast_nonneg.mpr (hσ X Y), hid⟩

/--
Flow balance equations with rational weights. If `lam` and `w`
are rational, then the weights `μ` and `σ` that balance a
Shannon-flow inequality can be chosen rational.
-/
public theorem isShannonFlowInequality_iff_exists_rat_excess_eq {lam : Finset V → ℚ}
    {w : Finset V → Finset V → ℚ} (hlam : ∀ B, 0 ≤ lam B) (hsum : ∑ B, lam B = 1)
    (hw : ∀ X Y, 0 ≤ w X Y) :
    IsShannonFlowInequality (fun B => (lam B : ℝ)) (fun X Y => (w X Y : ℝ)) ↔
      ∃ μ σ : Finset V → Finset V → ℚ, (∀ X Y, 0 ≤ μ X Y) ∧ (∀ X Y, 0 ≤ σ X Y) ∧
        ∀ Z, Z ≠ ∅ → excess (fun X Y => (w X Y : ℝ)) (fun X Y => (μ X Y : ℝ))
          (fun X Y => (σ X Y : ℝ)) Z = lam Z := by
  constructor
  · intro hSF
    -- The coefficients of the inequality, as rational numbers.
    let a : Finset V → ℚ := fun Z =>
      (∑ X, ∑ Y with X ∪ Y = Z, w X Y) - ∑ Y, w Z Y - lam Z
    have hcoeff : ∀ Z, (a Z : ℝ) = excess (fun X Y => (w X Y : ℝ)) 0 0 Z - lam Z := fun Z => by
      simp only [a, excess, Pi.zero_apply, Finset.sum_const_zero, sub_zero, add_zero]
      push_cast
      rfl
    have ha : IsShannonInequality fun X => (a X : ℝ) := by
      simp only [hcoeff]
      exact (isShannonFlowInequality_iff_isShannonInequality.mp hSF).2.2.2
    obtain ⟨μ, σ, hμ, hσ, hbal⟩ := exists_rat_excess_eq ha
    refine ⟨μ, σ, hμ, hσ, fun Z hZ => ?_⟩
    have h := hbal Z hZ
    rw [hcoeff] at h
    simp only [excess, Pi.zero_apply, Finset.sum_const_zero, sub_zero, add_zero, zero_sub] at h ⊢
    linarith
  · rintro ⟨μ, σ, hμ, hσ, hbal⟩
    refine (isShannonFlowInequality_iff_excess_eq (fun B => Rat.cast_nonneg.mpr (hlam B)) ?_
      fun X Y => Rat.cast_nonneg.mpr (hw X Y)).mpr
      ⟨_, _, fun X Y => Rat.cast_nonneg.mpr (hμ X Y), fun X Y => Rat.cast_nonneg.mpr (hσ X Y), hbal⟩
    exact_mod_cast hsum

end Polymatroid
