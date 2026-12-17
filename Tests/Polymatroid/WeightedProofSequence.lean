/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.IdentityForm
import DBLib.Polymatroid.WeightedProofSequence
import Lean
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Ordinary-import clients of weighted proof sequences. Five steps
of weight one half prove the triangle inequality. A single step
can have any nonnegative weight that the current weights cover,
and it is rejected when they do not cover it or when its weight
is negative.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid

private def sources : Multiset (CondTerm (Fin 3)) := {⟨∅, {0, 1}⟩, ⟨∅, {1, 2}⟩, ⟨∅, {0, 2}⟩}

private def steps : List (ProofStep (Fin 3)) :=
  [.decomposition {0} {1}, .submodularity {0} {1} {2}, .composition {0, 2} {1},
    .submodularity ∅ {0} {1, 2}, .composition {1, 2} {0}]

private theorem proves_triangle : Proves steps sources {{0, 1, 2}, {0, 1, 2}} := by
  refine ⟨{⟨∅, {0, 1, 2}⟩, ⟨∅, {0, 1, 2}⟩}, ?_, by decide +kernel⟩
  simp only [steps, IsProofSequence]
  decide +kernel

/- The target has unit weight, and each of the source terms has weight one half. -/
private theorem weightedProves_triangle :
    WeightedProves (steps.map fun s => ⟨1 / 2 * 1, s⟩)
      (fun X Y => 1 / 2 * sources.count ⟨X, Y⟩) (fun B => if B = {0, 1, 2} then 1 else 0) := by
  have h := proves_triangle.weightedProves.scale (c := 1 / 2) (by norm_num)
  rw [List.map_map] at h
  obtain ⟨w', hSeq, hlam⟩ := h
  refine ⟨w', hSeq, fun B => le_trans ?_ (hlam B)⟩
  dsimp only
  split_ifs with hB
  · rw [hB, show ({{0, 1, 2}, {0, 1, 2}} : Multiset (Finset (Fin 3))).count {0, 1, 2} = 2 by
      decide +kernel]
    norm_num
  · positivity

/- Soundness turns the weighted steps into an inequality. -/
example (h : Polymatroid (Fin 3)) :
    h {0, 1, 2} ≤ 1 / 2 * h {0, 1} + 1 / 2 * h {1, 2} + 1 / 2 * h {0, 2} := by
  have hLe := weightedProves_triangle.sum_le (fun X Y => by positivity) h
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc,
    ← Finset.mul_sum, sum_count_term_mul _ fun X Y => h.cond Y X] at hLe
  simp only [sources, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, h.cond_empty] at hLe
  linarith

/- The weight `c` on `h(01)`, and the step that moves weight `c` from `h(01)` to `h(0)`. -/
private def pair (c : ℝ) : Finset (Fin 2) → Finset (Fin 2) → ℝ :=
  fun X Y => if X = ∅ ∧ Y = {0, 1} then c else 0

private def drop (c : ℝ) : WeightedStep (Fin 2) := ⟨c, .monotonicity {0} {1}⟩

private theorem count_drop (c : ℝ) (X Y : Finset (Fin 2)) :
    (drop c).step.consumes.count ⟨X, Y⟩ = if X = ∅ ∧ Y = {0, 1} then 1 else 0 := by
  revert X Y
  simp only [drop, ProofStep.consumes]
  decide +kernel

/- One step moves any weight `c ≥ 0`, however large. -/
example {c : ℝ} (hc : 0 ≤ c) :
    WeightedProves [drop c] (pair c) (fun B => if B = {0} then c else 0) := by
  refine ⟨_, ⟨hc, fun X Y => ?_, rfl⟩, fun B => ?_⟩
  · rw [count_drop, pair]
    split_ifs
    · rw [Nat.cast_one]
      exact (mul_one c).le
    · rw [Nat.cast_zero]
      exact (mul_zero c).le
  · have hProd : (drop c).step.produces.count ⟨∅, B⟩ = if B = {0} then 1 else 0 := by
      revert B
      simp only [drop, ProofStep.produces]
      decide +kernel
    rw [WeightedStep.apply, count_drop, hProd, pair]
    change _ ≤ _ - c * _ + c * _
    simp only [true_and]
    split_ifs <;> norm_num

/- A step cannot move more weight than its term has. -/
example (w' : Finset (Fin 2) → Finset (Fin 2) → ℝ) :
    ¬ IsWeightedProofSequence [drop 2] (pair 1) w' := by
  rintro ⟨_, hCover, _⟩
  have h := hCover ∅ {0, 1}
  rw [count_drop, pair, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩] at h
  norm_num [drop] at h

/- Step weights cannot be negative, so steps cannot run backwards. -/
example (w w' : Finset (Fin 2) → Finset (Fin 2) → ℝ) :
    ¬ IsWeightedProofSequence [drop (-1)] w w' := by
  rintro ⟨h, _⟩
  norm_num [drop] at h

/- Selected results rely on standard axioms only. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`Polymatroid.WeightedStep.sum_apply_le, `Polymatroid.IsWeightedProofSequence.sum_le,
      `Polymatroid.WeightedProves.sum_le, `Polymatroid.WeightedProves.scale,
      `Polymatroid.WeightedProves.add, `Polymatroid.Proves.weightedProves,
      `Polymatroid.isShannonFlowInequality_iff_exists_weightedProves,
      ``weightedProves_triangle] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
