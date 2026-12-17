/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.Shearer
import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
Ordinary-import clients of Shannon-flow inequalities and
Shearer's lemma. A flow with a conditional term is balanced by
hand, the triangle inequality follows from Shearer's lemma, and
weights that leave a variable uncovered are rejected.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid ShannonFlow

/- The terms `h(0)` and `h(1 | 0)`, each with unit weight. -/
private def chain (X Y : Finset (Fin 2)) : ℝ :=
  (if X = ∅ then if Y = {0} then 1 else 0 else 0) + if X = {0} then if Y = {1} then 1 else 0 else 0

/- The chain `h(01) ≤ h(0) + h(1 | 0)` balances without any other inequality. -/
example : IsShannonFlowInequality (Pi.single {0, 1} 1) chain := by
  refine (isShannonFlowInequality_iff_excess_eq (fun B => ?_) ?_ (fun X Y => ?_)).mpr
    ⟨0, 0, ⟨fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ h => absurd rfl h,
      fun _ _ h => absurd rfl h⟩, excess_eq_iff.mpr fun g hg => ?_⟩
  · rw [Pi.single_apply]
    split_ifs <;> first | exact zero_le_one | exact le_rfl
  · simp only [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · refine add_nonneg ?_ ?_ <;> split_ifs <;> first | exact zero_le_one | exact le_rfl
  · simp only [chain, Pi.single_apply, add_mul, ite_mul, one_mul, zero_mul, Pi.zero_apply,
      Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.empty_union, hg]
    rw [show ({0} ∪ {1} : Finset (Fin 2)) = {0, 1} by decide]
    linarith

/- With `V` as the only target, its excess is at least one and the others are nonnegative. -/
example (w : Finset (Fin 2) → Finset (Fin 2) → ℝ) (hw : ∀ X Y, 0 ≤ w X Y) :
    IsShannonFlowInequality (Pi.single Finset.univ 1) w ↔
      ∃ μ σ : Finset (Fin 2) → Finset (Fin 2) → ℝ, IsWitnessWeights μ σ ∧
        (∀ Z, Z ≠ ∅ → Z ≠ Finset.univ → 0 ≤ excess w μ σ Z) ∧ 1 ≤ excess w μ σ Finset.univ :=
  isShannonFlowInequality_single_iff_le_excess (by decide) hw

/- The target weights must add up to one, so a doubled target is not allowed. -/
example (w : Finset (Fin 2) → Finset (Fin 2) → ℝ) :
    ¬ IsShannonFlowInequality (Pi.single {0, 1} 2) w := by
  intro hSF
  have h := hSF.target_sum
  simp only [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  linarith

/- Every vertex of the triangle lies on two edges. -/
example (h : Polymatroid (Fin 3)) : 2 * h {0, 1, 2} ≤ h {0, 1} + h {1, 2} + h {0, 2} := by
  have hLe := shearer_of_le_card (I := Finset.univ) (F := ![{0, 1}, {1, 2}, {0, 2}]) (k := 2)
    (by decide) h
  rw [Fin.sum_univ_three, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide] at hLe
  exact hLe

/- The edge `{0, 1}` alone does not cover the triangle. -/
example : ¬ ∀ h : Polymatroid (Fin 3),
    h Finset.univ ≤ ∑ F, (Pi.single {0, 1} 1 : Finset (Fin 3) → ℝ) F * h F := by
  intro hAll
  have hCover := (shearer fun F => by
    rw [Pi.single_apply]
    split_ifs <;> first | exact zero_le_one | exact le_rfl).mp hAll 2
  rw [Finset.sum_filter, Finset.sum_eq_zero fun F _ => ?_] at hCover
  · exact absurd hCover (not_le.mpr zero_lt_one)
  · split_ifs with hF
    · exact Pi.single_eq_of_ne (fun hEq => absurd (hEq ▸ hF) (by decide)) 1
    · rfl

/- Selected results rely on standard axioms only. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`Polymatroid.isShannonFlowInequality_iff_isShannonInequality,
      `Polymatroid.ShannonFlow.excess_eq_iff, `Polymatroid.isShannonFlowInequality_iff_excess_eq,
      `Polymatroid.isShannonFlowInequality_iff_exists_identity,
      `Polymatroid.isShannonFlowInequality_iff_le_excess,
      `Polymatroid.isShannonFlowInequality_single_iff_le_excess,
      `Polymatroid.ShannonFlow.sum_excess,
      `Polymatroid.isShannonFlowInequality_iff_isFractionalEdgeCover, `Polymatroid.shearer,
      `Polymatroid.shearer_of_le_card] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
