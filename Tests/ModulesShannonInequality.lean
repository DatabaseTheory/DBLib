/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.Instances
import DBLib.Polymatroid.Farkas
import DBLib.Polymatroid.RationalWitness
import DBLib.Polymatroid.ShannonInequality
import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith

/-!
Ordinary-import clients of Shannon inequalities. The triangle
inequality `2 h(xyz) ≤ h(xy) + h(yz) + h(xz)` is a Shannon
inequality, and reversed monotonicity is not. Farkas' lemma
applies over the rationals, and witnesses can be read off
Shannon inequalities and checked against them.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid

private theorem sum_single_mul (h : Polymatroid (Fin 3)) (c : ℝ) (Y : Finset (Fin 3)) :
    ∑ X, (Pi.single Y c : Finset (Fin 3) → ℝ) X * h X = c * h Y := by
  simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/- Two submodularity steps prove the triangle inequality. -/
example : IsShannonInequality (Pi.single {0, 1} 1 + Pi.single {1, 2} 1 + Pi.single {0, 2} 1 -
    Pi.single {0, 1, 2} 2 : Finset (Fin 3) → ℝ) := by
  intro h
  simp only [Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sum_single_mul]
  have h₁ := h.submodular {0, 1} {1, 2}
  have h₂ := h.submodular {1} {0, 2}
  rw [show ({0, 1} ∪ {1, 2} : Finset (Fin 3)) = {0, 1, 2} by decide,
    show ({0, 1} ∩ {1, 2} : Finset (Fin 3)) = {1} by decide] at h₁
  rw [show ({1} ∪ {0, 2} : Finset (Fin 3)) = {0, 1, 2} by decide] at h₂
  linarith [h.nonneg ({1} ∩ {0, 2})]

/- The Dirac polymatroid of `0` violates `h(∅) ≥ h({0})`. -/
example : ¬ IsShannonInequality (Pi.single ∅ 1 - Pi.single {0} 1 : Finset (Fin 3) → ℝ) := by
  intro hAll
  have h := hAll (Polymatroid.dirac 0)
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sum_single_mul] at h
  rw [Polymatroid.map_empty, Polymatroid.dirac_apply, if_pos (Finset.mem_singleton_self 0)] at h
  linarith

/- Farkas' lemma gives rational weights for rational inequalities. -/
example (a : Fin 2 → (Fin 3 → ℚ) →ₗ[ℚ] ℚ) (c : (Fin 3 → ℚ) →ₗ[ℚ] ℚ)
    (h : ∀ x, 0 ≤ a 0 x → 0 ≤ a 1 x → 0 ≤ c x) :
    ∃ w : Fin 2 → ℚ, (∀ i, 0 ≤ w i) ∧ ∀ x, c x = w 0 * a 0 x + w 1 * a 1 x := by
  obtain ⟨w, hw, hc⟩ := farkas Finset.univ a c fun x hx =>
    h x (hx 0 (Finset.mem_univ _)) (hx 1 (Finset.mem_univ _))
  refine ⟨w, fun i => hw i (Finset.mem_univ i), fun x => ?_⟩
  rw [hc x, Fin.sum_univ_two]

/- The witness of a monotonicity inequality is an identity between all set functions. -/
example : ∃ μ σ : Finset (Fin 3) → Finset (Fin 3) → ℝ,
    IsWitnessWeights μ σ ∧ ∀ h : Finset (Fin 3) → ℝ,
      ∑ X, (Pi.single {0, 1} 1 - Pi.single {0} 1 : Finset (Fin 3) → ℝ) X * (h X - h ∅) =
        ∑ X, ∑ Y, μ X Y * (h Y - h X) +
        ∑ X, ∑ Y, σ X Y * (h X + h Y - h (X ∪ Y) - h (X ∩ Y)) :=
  isShannonInequality_iff_exists_witness.mp (isShannonInequality_mono (by decide))

/- With rational coefficients, the weights are rational and the identity is still about real `h`. -/
example (X Y : Finset (Fin 3)) (hXY : X ⊆ Y) : ∃ μ σ : Finset (Fin 3) → Finset (Fin 3) → ℚ,
    IsWitnessWeights μ σ ∧ ∀ h : Finset (Fin 3) → ℝ,
      ∑ Z, (((if Z = Y then 1 else 0) - (if Z = X then 1 else 0) : ℚ) : ℝ) * (h Z - h ∅) =
        ∑ X, ∑ Y, (μ X Y : ℝ) * (h Y - h X) +
        ∑ X, ∑ Y, (σ X Y : ℝ) * (h X + h Y - h (X ∪ Y) - h (X ∩ Y)) := by
  refine isShannonInequality_iff_exists_rat_witness.mp ?_
  convert isShannonInequality_mono hXY using 1
  ext Z
  simp only [Pi.sub_apply, Pi.single_apply, Rat.cast_sub, apply_ite (Rat.cast : ℚ → ℝ),
    Rat.cast_one, Rat.cast_zero]

/- A witness proves an inequality. Here one submodularity inequality has unit weight. -/
example : IsShannonInequality (fun X : Finset (Fin 2) =>
    if X = {0} then 1 else if X = {1} then 1 else if X = {0, 1} then -1 else 0) := by
  refine isShannonInequality_iff_exists_witness.mpr
    ⟨fun _ _ => 0, fun X Y => if X = {0} then if Y = {1} then 1 else 0 else 0,
      ⟨fun _ _ => le_rfl, fun X Y => ?_, fun _ _ h => absurd rfl h, fun X Y h => ?_⟩, fun h => ?_⟩
  · dsimp only
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl
  · split_ifs at h with hX hY
    · rw [hX, hY]
      decide
    · exact absurd rfl h
    · exact absurd rfl h
  · have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    have h₁ : ({0} : Finset (Fin 2)) ≠ {1} := by decide
    have h₂ : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
    have h₃ : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
    have h₄ : (∅ : Finset (Fin 2)) ≠ {0} := by decide
    have h₅ : (∅ : Finset (Fin 2)) ≠ {1} := by decide
    have h₆ : (∅ : Finset (Fin 2)) ≠ {0, 1} := by decide
    have h₇ : ({0} ∪ {1} : Finset (Fin 2)) = {0, 1} := by decide
    have h₈ : ({0} ∩ {1} : Finset (Fin 2)) = ∅ := by decide
    simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.mem_univ, if_true, zero_add, h₇, h₈]
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [h₁.symm, h₂, h₃, h₄, h₅, h₆, if_true, if_false]
    linarith

/- Selected results rely on standard axioms only. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`Polymatroid.isShannonInequality_mono, `Polymatroid.isShannonInequality_submodular,
      `Polymatroid.IsShannonInequality.conic, `Polymatroid.farkas, `Polymatroid.farkas_iff_mem_hull,
      `Polymatroid.isShannonInequality_iff_exists_witness, `Polymatroid.exists_witness,
      `Polymatroid.isShannonInequality_iff_exists_rat_witness,
      `Polymatroid.isShannonFlowInequality_iff_exists_rat_excess_eq] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
